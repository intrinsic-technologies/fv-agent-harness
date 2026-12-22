import Kernel.Proofs.PrepQuietNearStep
import Kernel.Proofs.PrepQuietNearForm
import Kernel.Proofs.PrepCertBase

namespace Kernel.Proofs.Direct.PrepCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.GrubBoot
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Form

private theorem branch_result (s : X86.State Ram) (q : IRQ.Quiet s)
    (n : Nat) (take : Bool) (fall dest : Addr) :
    Realizes s (afterStep s n fun t => branchState t take fall dest)
      ⟨if take then dest else fall, s.GPR, s.RFLAGS, .none⟩ := by
  cases take
  · exact ⟨rfl,branch_rip s q n false fall dest,rfl,rfl,rfl,.same⟩
  · exact ⟨rfl,branch_rip s q n true fall dest,rfl,rfl,rfl,.same⟩

theorem jccNear_ok (cc : BitVec 4) (d : BitVec 32) : Verified (jccNear cc d) := by
  intro inst mm dm sm tick s h _ hc g
  have step := PrepQuiet.jcc_rel32 s h.armed cc d (h.encodedAt hc) (h.low hc)
    (fun yes => h.bounded (g yes))
  exact ⟨trivial,_,step,branch_record s 6
    (fun f => condHolds cc (StatusFlags.ofRFLAGS f)) (BitVec.add (BitVec.add s.RIP 6#64) (d.signExtend 64)),
    branch_result s h.armed.ready 6 (condHolds cc (StatusFlags.ofRFLAGS s.RFLAGS))
      (BitVec.add s.RIP 6#64) (BitVec.add (BitVec.add s.RIP 6#64) (d.signExtend 64))⟩

theorem jmpNear_ok (d : BitVec 32) : Verified (jmpNear d) := by
  intro inst mm dm sm tick s h _ hc g
  have step := PrepQuiet.jmp_rel32 s h.armed d (h.encodedAt hc) (h.low hc)
    (h.bounded g)
  exact ⟨trivial,_,step,branch_record s 5 (fun _ => true) (BitVec.add (BitVec.add s.RIP 5#64) (d.signExtend 64)),
    rfl,rfl,rfl,rfl,rfl,.same⟩

theorem jccNear_local (cc d) : Local (jccNear cc d) :=
  local_of_mem fun _ _ _ g => ⟨g,fun _ => rfl⟩

theorem jmpNear_local (d) : Local (jmpNear d) :=
  local_of_mem fun _ _ _ g => ⟨g,fun _ => rfl⟩

end Form

variable {w : InitialWorld} {l : Loader} {n : Nat} {x : View} {Q : View → Prop}
variable {pc : Addr} {cc : BitVec 4} {d : BitVec 32}

theorem Cert.jccNear (site : Site pc (Form.jccNear cc d)) (dest fall : Addr)
    (hd : pc+6+d.signExtend 64 = dest) (hf : pc+6 = fall)
    (td : inText dest) (tf : inText fall) (ip : x.pc = pc)
    (cont : Cert w l n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then dest else fall} Q) :
    Cert w l (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ⟨?_,trivial,?_⟩
  · change _ → (x.pc + 6 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]
    exact fun _ => Nat.lt_trans td.2 (by decide)
  · change inText (if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
      x.pc+6+d.signExtend 64 else x.pc+6)
    rw [ip,hd,hf]
    split <;> assumption
  · change Cert w l n {x with pc := (if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
      x.pc+6+d.signExtend 64 else x.pc+6)} Q
    rw [ip,hd,hf]
    exact cont

theorem Cert.jmpNear (site : Site pc (Form.jmpNear d)) (dest : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (td : inText dest) (ip : x.pc = pc)
    (cont : Cert w l n {x with pc := dest} Q) : Cert w l (n+1) x Q := by
  have eq : x.pc+5+d.signExtend 64 = dest := by rw [ip,hd]
  refine .issue site ip ?_ fun _ => ⟨?_,trivial,?_⟩
  · change (x.pc+5+d.signExtend 64).toNat < 2^30
    rw [eq]
    exact Nat.lt_trans td.2 (by decide)
  · change inText (x.pc+5+d.signExtend 64)
    rw [eq]
    exact td
  · change Cert w l n {x with pc := x.pc+5+d.signExtend 64} Q
    rw [eq]
    exact cont

macro "prep_jcc_near " site:term:max " to " dest:term:max " else " fall:term:max : tactic =>
  `(tactic| refine Cert.jccNear $site $dest $fall (by decide +kernel) (by decide)
    (by unfold inText; decide) (by unfold inText; decide) rfl ?_)

macro "prep_jmp_near " site:term:max " to " dest:term:max : tactic =>
  `(tactic| refine Cert.jmpNear $site $dest (by decide +kernel) (by unfold inText; decide) rfl ?_)

end Kernel.Proofs.Direct.PrepCert
