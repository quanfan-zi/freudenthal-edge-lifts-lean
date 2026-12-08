import Lake
open Lake DSL

package leanProject where
  version := v!"0.1.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0"

@[default_target]
lean_lib LeanProject where
  srcDir := ".."
  globs := #[.one `LeanProject.QuarticProof.Verified,
    .submodules `LeanProject.AlgebraicProof,
    .one `LeanProject.Lemma4_1, .one `LeanProject.Lemma4_2,
    .one `LeanProject.Theorem4_3, .one `LeanProject.Section4_4,
    .one `LeanProject.Lemma4_5, .one `LeanProject.Theorem4_7]
