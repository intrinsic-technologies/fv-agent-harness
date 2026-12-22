import Kernel.Proofs.SlotModelDispatchRule
import Kernel.Proofs.SysTransitionServiceInput

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.Safe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

dispatch_check Cert.atPc
dispatch_check Cert.jcc
dispatch_check Cert.jcc32
dispatch_check Cert.jump
dispatch_check Route.trans
dispatch_check compare_short
dispatch_check compare_near
dispatch_check routeNetTx
dispatch_check routeNetRx
dispatch_check routeReadApiToken
dispatch_check number_check

variable {i : Fin 16} {x : View} {ret : Addr}

theorem pushLog (h : Caller i ret x) (v : Addr) :
    Avoids SlotModel.LoaderBoundary.Protected (Write.store (x.regs[4]-8) v).journal := by
  have := h.lo
  have := h.hi
  refine SlotModel.LoaderBoundary.protectedStore ?_ ?_ ?_ ?_
  all_goals try unfold Separate
  all_goals rw [h.sp]
  all_goals try simp only [BitVec.reduceToNat]
  all_goals omega

theorem prologue (h : Caller i ret x) : Proof 6 x (Checked x) := by
  apply AvoidCert.atPc h.pc
  slot_protected_step ip208280 with []
  · exact h.stack
  · exact pushLog h _
  slot_protected_step ip208281 with []
  slot_protected_step ip208284 with []
  · exact h.field (off := 0x270) (by decide)
  slot_protected_step ip20828b with []
  refine AvoidCert.weaken (number_check (number x) ?_ ?_) ?_
  · rfl
  · simpa [number,pushed,bump] using h.read (off := 0x270) (by decide)
  rintro y ⟨pc,regs,ram⟩
  refine ⟨pc,?_,?_,?_,?_,?_,ram⟩
  · rw [regs]
    simpa [number,pushed,bump] using h.read (off := 0x270) (by decide)
  · simp [regs]
  · simp [regs]
  · simp [regs]
  · intro j hj keep
    simp at keep
    simp [regs,Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2.1,Ne.symm keep.2.2.2]

dispatch_check load_arguments
dispatch_check Selected.travel
dispatch_check select
dispatch_check select_raw
dispatch_check pointer_check
dispatch_check gate_step
dispatch_check check_current
dispatch_check check_state
dispatch_check check_cap
dispatch_check reload_service
dispatch_check raw_branch
dispatch_check tail_call
dispatch_check tail2084da
dispatch_check tail2082d4
dispatch_check tail2083b2
dispatch_check tail208476
dispatch_check tail208354
dispatch_check tail20845e
dispatch_check tail2083f8
dispatch_check tail2084e0
dispatch_check tail20843e
dispatch_check tail20831a
dispatch_check tail2083d2
dispatch_check tail208482
dispatch_check tail208388
dispatch_check tail20846a
dispatch_check tail20842c
dispatch_check tail2084ec
dispatch_check tail2084f8
dispatch_check tail2082fa
dispatch_check tail208452
dispatch_check tail2083c2
dispatch_check tail20847c
dispatch_check tail20836e
dispatch_check tail208464
dispatch_check tail208412
dispatch_check tail2084e6
dispatch_check tail2084f2
dispatch_check tail20833a
dispatch_check tail208458
dispatch_check tail2083e2
dispatch_check tail208488
dispatch_check tail2083a2
dispatch_check tail208470
dispatch_check tail208438
dispatch_check tail2084d4
dispatch_check tail2084fe
dispatch_check to_handler
dispatch_check call_handler
dispatch_check raw_allowed
dispatch_check raw_service
dispatch_check select_service
dispatch_check service_cap
dispatch_check service_branch
dispatch_check service_allowed
dispatch_check service_input
dispatch_check Handler.service_input
end Kernel.Proofs.Direct.SlotModel.SysTransition.Safe

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-- The service reaches the token reader with its own user buffer and size.
    Keep both intermediate states so the caller can reuse the saved frame. -/
theorem Origin.token_entry [Kernel.Proofs.NetworkConfig]
    {s : TraceStates} {j : Nat} {i : Fin 16} {ip : Addr} {x : View}
    (orig : Origin s j i ip x) (svc : Transport.service KernelLinkMap.pinned s j)
    (nr : regRax (s j).cpu = 36) :
    Safe.Proof 197 x (fun z =>
      z.pc = 0x200a3e ∧ z.regs[7] = 0x20d210 ∧
      z.regs[6] = regRdi (s j).cpu ∧ z.regs[2] = regRsi (s j).cpu ∧
      ∃ y u, Fresh 0 x y ∧ Handler y 36 0x200cae u ∧ z.regs = u.regs ∧ z.ram = u.ram) := by
  have slot : i = 0 := Option.some.inj (orig.entered.2.1.symm.trans svc.2.1)
  subst i
  apply AvoidCert.bind (k := 35) (LoaderBoundary.protectedOrigin orig)
  intro y f
  obtain ⟨savedNr,di,si,_⟩ := f.user _ orig.regs
  have token := savedNr.trans nr
  have ok := (permitted_iff orig.roles orig.entered orig.runnable orig.current
    (orig.guards.trans f.guards)).mpr svc
  have path := Safe.service_allowed f.toCaller (Or.inr token) ok
  rw [token] at path
  change Safe.Proof 33 y (Handler y 36 0x200cae) at path
  apply AvoidCert.bind (k := 2) path
  intro u out
  have branch := Safe.Handler.service_input out f.toCaller (.inr rfl)
  rw [token,ite_eq_right (by decide : (36 : Addr) ≠ 35)] at branch
  apply branch.weaken
  rintro z ⟨pc,regs,mem⟩
  have args := out.args 0
  refine ⟨pc,?_,?_,?_,y,u,f,out,regs,mem⟩
  · rw [regs,out.keep 7 (by decide) (by decide),f.proc]
    rfl
  · rw [regs]
    exact args.2.1.trans di
  · rw [regs]
    exact args.2.2.1.trans si

end Kernel.Proofs.Direct.SlotModel.SysTransition
