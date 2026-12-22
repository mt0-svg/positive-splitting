#!/bin/sh
# Writes STATEMENTS.md: for each numbered statement of paper/main.tex (number from paper/main.aux, so build the
# paper first), the Lean declarations of its \lean macro and the files that declare them. Fails when a name is
# declared nowhere in the package.
# Usage: sh paper/statement_map.sh [LEAN_ROOT] > STATEMENTS.md, from the directory that holds paper/ and the
# package, LEAN_ROOT being the directory that holds PositiveSplitting/ (default: the current directory).
root=${1:-.}
tex=paper/main.tex
aux=paper/main.aux
[ -f "$aux" ] || { echo "no $aux: build the paper first" >&2; exit 1; }
echo "# From the paper to the proof"
echo
echo "The Lean declarations behind each numbered statement of the paper, all proved, with the axioms \`propext\`, \`Classical.choice\` and \`Quot.sound\` only. \`paper/statement_map.sh\` writes this table from the TeX source. Comparator checks the theorems of \`config.json\` against \`PositiveSplitting/Challenge.lean\` and those of \`config-stages.json\` against \`PositiveSplitting/ChallengeStages.lean\`; the proofs reach them through \`PositiveSplitting.Solution\`."
echo
echo "| Paper | Lean | File |"
echo "| --- | --- | --- |"
# The names under which a declaration of PositiveSplitting can be written: its full name without the root
# namespace, then that name without each leading namespace in turn.
names() { s=${1#PositiveSplitting.}; a=$s; while case $s in *.*) true ;; *) false ;; esac; do s=${s#*.}; a="$a|$s"; done; printf "%s" "$a" | sed "s/\\./\\\\./g"; }
# The first of the files found, in order, that opens the namespace of the name, if the name has one; else the first.
pick() { rel=${1#PositiveSplitting.}; ns=; case $rel in *.*) ns=${rel%.*} ;; esac; first=; while read -r c; do [ -n "$first" ] || first=$c; if [ -z "$ns" ] || grep -qE "^namespace (PositiveSplitting\\.)?([A-Za-z0-9_.]*\\.)?$ns\$" "$c"; then echo "$c"; return; fi; done; echo "$first"; }
missing=0
grep -v '^%' "$tex" | awk '
/\\begin\{(definition|theorem|lemma|proposition|corollary)\}/ { env = $0; sub(/.*\\begin\{/, "", env); sub(/\}.*/, "", env); inenv = 1; lab = ""; ln = "" }
inenv && /\\label\{/ && lab == "" { lab = $0; sub(/.*\\label\{/, "", lab); sub(/\}.*/, "", lab) }
inenv && /\\lean\{/ { ln = $0; sub(/.*\\lean\{/, "", ln); sub(/\}.*/, "", ln) }
/\\end\{(definition|theorem|lemma|proposition|corollary)\}/ && inenv { print env "\t" lab "\t" ln; inenv = 0 }
' > /tmp/statement_map.$$
while IFS="$(printf '\t')" read -r env lab ln; do
  num=$(grep "\\\\newlabel{$lab}" "$aux" | sed 's/.*{{\([^}]*\)}.*/\1/')
  name=$(printf '%s' "$env" | sed 's/^./\U&/')
  decls=""; files=""
  for n in $(printf '%s' "$ln" | tr ',' ' '); do
    f=$(cd "$root" && grep -rlE "^(theorem|lemma|def|noncomputable def|abbrev|structure) ($(names $n))([ :({]|$)" PositiveSplitting \
      | grep -v 'PositiveSplitting/Challenge.lean\|PositiveSplitting/ChallengeStages.lean\|PositiveSplitting/Solution.lean\|PositiveSplitting/K3Statement.lean' | sort | pick "$n")
    [ -n "$f" ] || { echo "MISSING Lean name: $n" >&2; missing=1; }
    decls="${decls:+$decls, }\`$n\`"
    case ", $files, " in *", \`$f\`, "*) ;; *) files="${files:+$files, }\`$f\`" ;; esac
  done
  echo "| $name $num | $decls | $files |"
done < /tmp/statement_map.$$
rm -f /tmp/statement_map.$$
exit $missing
