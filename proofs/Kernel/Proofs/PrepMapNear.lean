import Kernel.Proofs.PrepMapBranch
import Kernel.Proofs.PrepQuietNear

namespace Kernel.Proofs.Direct.PrepMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {l : Loader} {x : View} {pc jump : Addr} {n : Nat}
variable {Q : View → Prop} {cc : BitVec 4} {d : BitVec 32}

theorem branchNear (site : PrepCert.Site pc (PrepCert.Form.jccNear cc d)) (b : Bool) (dest : Addr)
    (ip : x.pc = pc) (cond : condHolds cc (StatusFlags.ofRFLAGS x.flags) = b)
    (target : (if b then pc+6+d.signExtend 64 else pc+6) = dest) (ht : inText dest)
    (next : PrepCert.Cert w l n {x with pc := dest} Q) : PrepCert.Cert w l (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change condHolds cc (StatusFlags.ofRFLAGS x.flags) = true →
      (x.pc+6+d.signExtend 64).toNat < 2^30
    intro taken
    rw [← cond,taken,ite_eq_left rfl] at target
    rw [ip,target]
    exact Nat.lt_trans ht.2 (by decide)
  · let jumpIP := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
        x.pc+6+d.signExtend 64 else x.pc+6
    change inText jumpIP ∧ True ∧ PrepCert.Cert w l n {x with pc := jumpIP} Q
    have atDest : jumpIP = dest := by unfold jumpIP; rw [cond,ip,target]
    rw [atDest]
    exact ⟨ht,trivial,next⟩

theorem flagBranchNear {bs : List UInt8} {bits : Nat} {f : View → Runtime.Oracle → StatusFlags}
    (test : PrepCert.Site pc (Form.flagOp bs bits f))
    (site : PrepCert.Site jump (PrepCert.Form.jccNear cc d)) (b : Bool) (dest : Addr)
    (ip : x.pc = pc) (fall : pc + BitVec.ofNat 64 bs.length = jump)
    (target : (if b then jump+6+d.signExtend 64 else jump+6) = dest) (ht : inText dest)
    (cond : ∀ q, condHolds cc (f x q) = b)
    (next : ∀ flags, PrepCert.Cert w l n {x with pc := dest, flags := flags} Q) :
    PrepCert.Cert w l (n+2) x Q := by
  have here : x.pc + BitVec.ofNat 64 bs.length = jump := by rw [ip,fall]
  have text : inText (x.pc + BitVec.ofNat 64 bs.length) := by rw [here]; exact site.bytes.1
  refine .issue test ip trivial fun sample =>
    ⟨text,trivial,branchNear site b dest here ?_ target ht
      (next ((f x sample.oracle).store x.flags))⟩
  change condHolds cc (StatusFlags.ofRFLAGS ((f x sample.oracle).store x.flags)) = b
  rw [StatusFlags.ofRFLAGS_store]
  exact cond _

macro "map_flag_near " a:term:max j:term:max dir:term:max " to " dest:term:max : tactic =>
  `(tactic|
    (refine flagBranchNear $a $j $dir $dest (by first | rfl | assumption) (by decide +kernel)
      (by decide +kernel) (by unfold inText; decide) ?_ (fun _ => ?_)
     intro q))

end Kernel.Proofs.Direct.PrepMap
