# Development diagnostics relevant to verification

The final proof source was frozen after the successful strict build of the
two final declarations. The root assistant then rebuilt the complete local
dependency cone from source, independently of the worker's existing oleans.

During worker verification, a whole-namespace invocation of `leanchecker`
exited 139 without a declaration-level rejection diagnostic. The cause was
not established. The worker subsequently ran scoped replays in separate
processes; the final module and each of its 12 newly implemented modules
passed with exit code 0. No mathematical source was altered to bypass a
rejected proposition.

The definitive delivery evidence is the root's fresh 110-module source-build
receipt, the axiom audit and the kernel checks of the resulting full export.
The earlier scoped checks are supplemental, not a replacement for the final
exported dependency-cone checks.

The semantic audit also found a missing legacy umbrella dependency in the
initial package. The unchanged original `Price/Unique.lean` was included and
compiled, along with the original `Price.lean` umbrella. The 108-module main
proof cone was unchanged. The complete release now has 110 compiled project
modules plus the audit input.

The final verification used the explicitly recorded non-sandboxed Mac mode.
It does not claim execution inside a `bwrap` sandbox. See the raw checker log
and final verification report for the actual outcomes.
