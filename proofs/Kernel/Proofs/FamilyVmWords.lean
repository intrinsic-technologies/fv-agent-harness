import Kernel.Proofs.FamilyVmJEntry

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserMap (ReloadEvent)
open Kernel.Proofs.Direct.Schedule (cell procTF procTF_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin Fresh AnswerWords raxCell rax_nat rax_field
  trapWord AtDispatchEntry GuardBytes)
open Kernel.Proofs.Direct.Assembly.Slice (LaterUser)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {x y u z : View} {t : TraceStates} {j : Nat} {ip v : Addr}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState}

theorem cellByte (s : Fin 16) {k q : Nat} (hk : k < 22) (hq : q < 8) :
    (cell (procTF s) k + BitVec.ofNat 64 q).toNat = 0x20d410 + 912*s.val + 8*k + q := by
  have tf := procTF_nat s
  have ck : (cell (procTF s) k).toNat = (procTF s).toNat + 8*k := addr_sum _ _ (by omega)
  have cq : (cell (procTF s) k + BitVec.ofNat 64 q).toNat = (cell (procTF s) k).toNat + q :=
    addr_sum _ _ (by omega)
  omega

theorem trapByte {k q : Nat} (hk : k < 22) (ne : k ≠ 14) (hq : q < 8) :
    Unmap.safe s (cell (procTF s) k + BitVec.ofNat 64 q) ∧
      offResult s (cell (procTF s) k + BitVec.ofNat 64 q) := by
  have pos := cellByte s hk hq
  have ra := rax_nat s
  have sl := s.isLt
  refine ⟨⟨?_,outside_kept s (Direct.UserAlloc.kept.low s ?_ ?_)⟩,?_⟩
  · unfold Window; omega
  · omega
  · unfold Window; omega
  · unfold offResult Window
    rw [ra]
    omega

theorem handlerWords (f : Fresh s x y) (h : SysTransition.Handler y 20 0x200cae u) :
    ∀ k, k < 22 → WordAt u.ram (cell (procTF s) k) (trapWord x.regs k) := by
  have fr : Frame (fun q => ¬ Window 0x123ff10 8 q) y.ram u.ram := by
    rw [h.mem,SysTransition.pushed,f.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    apply hq
    change 0x123ff10 ≤ q.toNat at lo
    change q.toNat < 0x123ff10 + 8 at hi
    unfold Window
    omega
  intro k hk
  refine (f.words k hk).frame fr fun q hq => ?_
  have pos := cellByte s hk hq
  have sl := s.isLt
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
