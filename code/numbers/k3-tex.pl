#!/usr/bin/env perl
# Reads the polynomials printed in the displays of Lemma lem:design (I_2, I_3) and Lemma lem:family (G_2, G_3) of
# main.tex and writes them as PARI/GP assignments E2tex, E3tex, G2tex, G3tex, for k3.gp to compare with the
# closed forms of the formalization.
# Usage: perl k3-tex.pl main.tex > k3-tex.gp
use strict; use warnings;
local $/; my $tex = <>;
sub display {
  my ($label) = @_;
  $tex =~ /\\label\{\Q$label\E\}.*?\\\[(.*?)\\\]/s or die "no display after $label\n";
  return $1;
}
sub gp {
  my ($s) = @_;
  $s =~ s/%[^\n]*//g;
  $s =~ s/\\begin\{aligned\}|\\end\{aligned\}|\\qquad|\\quad|&|\\\\|\{\}|\\bigl|\\bigr|\\Bigl|\\Bigr|\s+//g;
  $s =~ s/\\tfrac\{(\d+)\}\{(\d+)\}/($1\/$2)/g;
  $s =~ s/\\tfrac\{(\d+)\}(\d)/($1\/$2)/g;
  $s =~ s/\\tfrac(\d)\{(\d+)\}/($1\/$2)/g;
  $s =~ s/\\tfrac(\d)(\d)/($1\/$2)/g;
  $s =~ s/J_1/J1/g; $s =~ s/J_2/J2/g;
  die "unconverted TeX: $s\n" if $s =~ /\\/;
  1 while $s =~ s/(J1|J2|[0-9)ywYWe])(?=J1|J2|[ywYWe(])/$1*/g;
  $s =~ s/(\^\d)\*?(?=\d)/$1*/g;
  return $s;
}
my $d = display('lem:design');
my ($e2, $e3) = $d =~ /I_2=(.*?),\\\\\s*I_3=(.*?)\.\s*\\end\{aligned\}/s or die "I_2, I_3 not found\n";
print "E2tex = ", gp($e2), ";\n";
print "E3tex = ", gp($e3), ";\n";
my $f = display('lem:family');
my ($g2, $g3) = $f =~ /G_2=(.*?),\\\\\s*G_3=(.*?)\.\s*\\end\{aligned\}/s or die "G_2, G_3 not found\n";
print "G2tex = ", gp($g2), ";\n";
print "G3tex = ", gp($g3), ";\n";
