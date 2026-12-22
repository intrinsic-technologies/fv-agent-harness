import Kernel.Proofs.BusCallSpec
import Kernel.Proofs.UserStepBusPush
import Kernel.Proofs.PrepNmiUserInstrNear
import Kernel.Proofs.UserInstrCanonical

namespace Kernel.Proofs.Direct.UserStepBus
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Machine (AddressSpace)
open JobChannel.Startup.Window (IsMapped)
open UserInstr.Branch (Called moved jumped)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {live : JobChannel.Startup.Window.Present} {i : Fin 16}

theorem callStore [inst : Bindings] (s : BusCpu) (A : AddressSpace) (load : Bool)
    (len : Nat) (target : Addr)
    (ready : letI := userFetchModel live i; IRQ.Armed s)
    (backed : UserRun.SlotBacked s.external.ram i)
    (stack : s.SS.is_stack = some true) (cs : s.CS.selector = 0x2b)
    (low : target.toNat < 2^47)
    (mapped : ∀ j < 8, IsMapped live ((pushAddr s).toNat + j))
    (cov : ∀ j < 8, A.vaToPa (pushAddr s + BitVec.ofNat 64 j) =
      some (slotByte i ((pushAddr s).toNat + j))) :
    let ret := BitVec.add s.RIP (BitVec.ofNat 64 len)
    let t := callFrom load (afterFetches (beforeFetch s) (len + 1)) ret
    (∀ u, UserState.Hardware inst i t → Called t target (.ok ()) u →
      u.Repeat_String_Operation = false → u.CS = s.CS → u.IA32_EFER.LMA = s.IA32_EFER.LMA →
      X86.Machine.step s = some (.next (finishStep u))) →
    CallResult i s A ret target := by
  letI := userFetchModel live i
  intro ret t run
  have fixed : fixedPart t = fixedPart s := by
    cases load <;> simp only [t,callFrom,cond,withNextIP,dataAccess,afterFetches,beforeFetch,
      resetStepFields,fixedPart]
  have ext : t.external = s.external := by cases load <;> rfl
  have model : Ready inst live i s := ready.model
  have ht : UserState.Hardware inst i t :=
    model.hw.transfer fixed (by rw [ext]; exact Frame.refl _)
  have canonical : UserAccess.canonical48 target = true := Except.ok.inj
    ((UserAccess.position target).symm.trans ((RunNmi.canonical48 _).mpr (.inl low)))
  have check := UserInstr.check_target ht.machine ht.flat target
  rw [ite_eq_left canonical] at check
  have sp : stackPtr t = stackPtr s := by cases load <;> rfl
  have ss : t.SS = s.SS := congrArg (·.SS) fixed
  have code : t.CS = s.CS := congrArg (·.CS) fixed
  obtain ⟨ph,push,span,coverage⟩ := pushStack (A := A) (live := live) ht
    (by rw [ext]; exact model.window) (by rw [ext]; exact backed) (by rw [ss]; exact stack)
    (by rw [code]; exact cs) (stackPtr t) ret (by rw [sp]; exact mapped) (by rw [sp]; exact cov)
  let u := moved (UserAccess.afterPush t (UserAccess.writes ph ret)) target (pushAddr t)
  have called : Called t target (.ok ()) u := .done check push rfl rfl
  have rest : fixedPart (finishStep u) = fixedPart s := by
    refine Eq.trans ?_ fixed
    simp only [u,finishStep,moved,jumped,Operand.write,UserAccess.afterPush,stackAccess,
      fixedPart,beforeFetch,resetStepFields]
  have step := run u ht called
    ((congrArg (·.Repeat_String_Operation) fixed).trans ready.ready.repeatClear)
    code (congrArg (·.IA32_EFER.LMA) fixed)
  obtain ⟨uart,status,stores⟩ := (span.confined ret).logs t.external
  have ram := store_ram coverage ret t.external
  rw [sp] at ram
  refine ⟨_,step,rest,quiet_of_fixedPart ready.ready rest,rfl,?_,?_,?_,?_,?_,
    uart.trans (congrArg (·.writesRev) ext),status.trans (congrArg (·.status) ext),
    (UserAccess.writes ph ret).reverse,
    stores.trans (by rw [ext]),fun x hx => span.confined ret x (List.mem_reverse.mp hx)⟩
  · cases load <;> rfl
  · cases load <;> rfl
  · cases load <;> rfl
  · cases load <;> rfl
  · exact ram.trans (by rw [ext]; rfl)

end Kernel.Proofs.Direct.UserStepBus
