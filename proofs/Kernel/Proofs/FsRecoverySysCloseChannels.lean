import Kernel.Proofs.FsRecoverySysCloseRetained

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.FsRun (RuntimeTables TableBytes Channels Owners number fileKind object
  KeepsPipe SkipsExec marked channels_of_rights slot_read pipe_nat active_pipe linked_pipe)
open Kernel.Proofs.Direct.ProcessRun (Roles RoleBytes role_eq live_before)
set_option autoImplicit false
set_option maxHeartbeats 330000
set_option maxRecDepth 8192
local notation "lm" => KernelLinkMap.pinned

variable {m n r : Ram} {w : InitialWorld} {t : TraceStates} {k l p : Nat}
  {i q : Fin 16} {d : Fin 32} {owner : Owners}

def NoAllocation (m n : Ram) : Prop :=
  ∀ q : Fin 4, ramReadU32 n (pipeAddr lm q.val) = 1 → ramReadU32 m (pipeAddr lm q.val) = 1

theorem NoAllocation.of_frame (fr : Frame TableBytes m n) : NoAllocation m n :=
  fun q h => ((TableBytes.channels fr).used q).trans h

theorem NoAllocation.trans (h : NoAllocation m n) (g : NoAllocation n r) :
    NoAllocation m r := fun q hp => h q (g q hp)

theorem active_used (rt : RuntimeTables w m) (nz : number m q d ≠ 0)
    (tag : fileKind m (number m q d) = 3 ∨ fileKind m (number m q d) = 4) :
    ramReadU32 m (pipeAddr lm (object m (number m q d))) = 1 := by
  obtain ⟨j,idx⟩ := file_index rt nz
  obtain ⟨kind,obj⟩ := file_fields m j idx
  have slot : slotNumber m q d = j.val + 1 := by rw [slot_read]; exact idx
  obtain ⟨p,eq,used,_,_⟩ := active_pipe rt.files rt.balanced rt.ends slot
    (by rw [kind]; exact tag)
  rw [← obj,eq]
  rw [Linked.pipeHeader_eq,linked_pipe,linked_pipe,linked_pipe,linked_pipe,linked_pipe,
    BitVec.add_zero] at used
  have bound := pipe_nat p.isLt
  apply UInt32.toNat_inj.mp
  rw [← read_dword m (pipeAddr lm p.val) (by rw [bound]; omega)]
  exact used

variable {sp bp r14 bx ip : Addr} {execOnly : Bool} {words : Nat}

theorem Result.unmarked (h : Result m execOnly sp bp r14 bx i words n) (st : Room sp 72)
    (nz : number n q d ≠ 0) (flag : marked (ramReadU32 n (fdAddr lm q d))) : q ≠ i := by
  intro eq
  subst q
  have full := ((h.retains st).slot i d nz).2
  unfold marked at flag
  rw [full] at flag
  cases execOnly with
  | false => exact nz (h.all st d).1
  | true => exact nz (h.exec st d flag).1

end Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
