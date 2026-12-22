import Kernel.Proofs.FamilyForkSuccessPeers
import Kernel.Proofs.ProcessRunChildVM

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.Schedule (procTF cell)
open Kernel.Proofs.Direct.SlotModel.SysTransition (trapWord)
open Assembly.Slice (PeerImage PeerStatus)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {m n : Ram} {p c : Fin 16} {x : View}

theorem childPeer (child : NewChild m p c n) (vm : ChildVM m p c n)
    (fsLow : (memLoad m (fieldAddr p 736) 64).toNat < 2^47)
    (saved : ∀ k, k < 22 → WordAt m (cell (procTF p) k) (trapWord x.regs k)) :
    PeerImage n c ∧ PeerStatus n c := by
  refine ⟨⟨vm.root,by rw [vm.fs]; exact fsLow,child.valid⟩,.saved child.state ⟨child.mode,x,0,?_⟩⟩
  intro k hk
  by_cases ax : k = 14
  · subst k
    rw [ite_eq_left rfl]
    exact child.zero
  · rw [ite_eq_right ax,← (saved k hk).read]
    exact child.words k hk ax

end Kernel.Proofs.Direct.SlotModel.ProcessRun
