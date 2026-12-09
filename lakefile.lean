import Lake
open Lake DSL

package sdp_formal where
  /- Style linters are off: they flag deprecated lemma names, unused binders and
     `simp` arguments, redundant or unreachable tactics, and `haveI`/`rwa`
     suggestions. None of them affects kernel checking or the axiom audit, and
     no proof term changes. Delete the list to see the full lint report.
     (`-D` takes the name as a separate argument; `-Dname=value` is ignored.) -/
  moreLeanArgs := #[
    "-D", "weak.linter.deprecated=false",
    "-D", "weak.linter.deprecated.syntax=false",
    "-D", "weak.linter.unusedSimpArgs=false",
    "-D", "weak.linter.unusedVariables=false",
    "-D", "weak.linter.extra.unnecessarySeqFocus=false",
    "-D", "weak.linter.extra.unreachableTactic=false",
    "-D", "weak.linter.unnecessarySimpa=false",
    "-D", "weak.linter.unnecessaryRwa=false",
    "-D", "weak.linter.unusedTactic=false",
    "-D", "weak.linter.style.haveILetI=false",
    "-D", "weak.linter.tacticAnalysis.rwaSuggestion=false"
  ]

require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

@[default_target]
lean_lib SDPFormal

@[default_target]
lean_lib Audit11

lean_lib Paper where
  globs := #[.andSubmodules `Paper]
lean_lib PaperAudit
lean_lib Verify11
