import Kernel.Proofs.SysTransitionRequest

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {i : Fin 16} {x y : View} {ret : Addr} {n : Nat}

theorem service_cap (call : Caller 0 ret x) (nr : ServiceNumber (number x))
    (current : memLoad x.ram 0x20d1f0 32 = 0) (state : memLoad x.ram 0x20d4c0 32 = 1) :
    Cert 28 x (Guarded (if memLoad x.ram 0x20d4d0 32 = 0 then 0x208298 else 0x2084c9) x) := by
  have prev := check_state call (select_service call nr) current
  rw [ite_eq_left state] at prev
  apply Cert.bind (m := 2) prev
  intro z hz
  refine gate_step (fall := 0x2084c9) (address := 0x20d4d0) call hz ip2084bc ip2084c3
    rfl (by decide +kernel) rfl (by decide +kernel) (by decide) (by decide) ?_
  change (if condHolds 4 (cmpSpec (memLoad x.ram 0x20d4d0 32) 0) then
    (0x208298 : Addr) else 0x2084c9) = _
  simp only [Direct.ProcessRun.cap_zero,beq_iff_eq]

theorem service_branch (nr : Addr) (h : ServiceNumber nr) :
    Route 0x2084ce (popSite nr.toNat) nr 2 := by
  rcases h with raw | rfl
  · exact raw_branch nr raw
  exact compare_short (taken := 0x2084fe) (fall := 0x2084d4) ip2084ce ip2084d2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem service_allowed (call : Caller i ret x) (nr : ServiceNumber (number x))
    (allow : Permitted i x) : Cert 33 x (Handler x (number x).toNat ret) := by
  obtain ⟨rfl,current,state,net⟩ := allow
  have pass := service_cap call nr current state
  rw [ite_eq_right net] at pass
  apply Cert.bind (m := 5) pass
  rintro y ⟨h,_⟩
  apply Cert.bind (m := 4) (reload_service call h)
  intro z hz
  apply Cert.bind (m := 2) (hz.travel (service_branch _ nr))
  intro u hu
  refine call_handler call hu.toArgs ?_ ?_ hu.pc
  · intro mmapNr
    rw [mmapNr] at nr
    exact absurd nr (by unfold ServiceNumber; decide)
  · rcases nr with (eq | eq) | eq <;> rw [eq] <;> decide

theorem service_denied (call : Caller i ret x) (nr : ServiceNumber (number x))
    (other : i ≠ 0) : Cert 24 x (Rejected x ret denied) :=
  raw_denied call nr other

theorem service_rejected (call : Caller i ret x) (nr : ServiceNumber (number x))
    (deny : ¬ Permitted i x) : ∃ cost, Cert cost x (Rejected x ret denied) := by
  by_cases slot : i = 0
  case neg => exact ⟨24,service_denied call nr slot⟩
  subst i
  by_cases current : memLoad x.ram 0x20d1f0 32 = 0
  case neg =>
    have stop := check_current call (select_service call nr)
    rw [ite_eq_right current] at stop
    exact ⟨26,stop.bind (m := 2) fun _ h => reject call h.1.toHeld h.1.pc h.2⟩
  by_cases state : memLoad x.ram 0x20d4c0 32 = 1
  case neg =>
    have stop := check_state call (select_service call nr) current
    rw [ite_eq_right state] at stop
    exact ⟨28,stop.bind (m := 2) fun _ h => reject call h.1.toHeld h.1.pc h.2⟩
  have net : memLoad x.ram 0x20d4d0 32 = 0 := by
    exact Decidable.byContradiction fun ne => deny ⟨rfl,current,state,ne⟩
  have stop := service_cap call nr current state
  rw [ite_eq_left net] at stop
  exact ⟨30,stop.bind (m := 2) fun _ h => reject call h.1.toHeld h.1.pc h.2⟩

/-- Total dispatch for all 64-bit operation numbers, including unsupported ones. -/
theorem dispatch (call : Caller i ret x) : ∃ cost, Cert cost x (Destination i ret x) := by
  unfold Destination
  split
  · exact ordinary call (by assumption)
  split
  · exact ⟨8,unknown call (by assumption)⟩
  have nr : ServiceNumber (number x) := by
    exact ServiceNumber.of_toNat (by omega)
  split
  · exact ⟨33,service_allowed call nr (by assumption)⟩
  · exact service_rejected call nr (by assumption)

theorem Handler.saved_number (h : Handler x n ret y) (call : Caller i ret x) :
    number y = number x := by
  unfold number saved
  rw [h.mem,h.keep 7 (by decide) (by decide)]
  exact call.read (off := 0x270) (by decide)

theorem ip200a30 : Site 0x200a30 (Form.cmpMem8 0x48 (.base 7 (.d32 0x270)) 35) :=
  ⟨Form.cmpMem8_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.cmpMem8_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem ip200a38 : Site 0x200a38 (Form.jcc32 4 0x8c92) :=
  ⟨Form.jcc32_ok _ _,Form.jcc32_local _ _,by decide +kernel,by intro s t; rfl⟩

/-- The shared input entry distinguishes RX from the token read using the saved trap frame. -/
theorem service_input (pc : x.pc = 0x200a30) (proc : x.regs[7] = 0x20d210) :
    Cert 2 x (fun y => y.pc = (if number x = 35 then 0x2096d0 else 0x200a3e) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  refine Cert.issue ip200a30 pc ?_ fun _ => ?_
  · change Inside Inputs (x.regs[7]+bump 0x270) 8
    rw [proc]
    direct_bounds
  change Cert 1 ⟨x.pc+8,x.regs,(cmpSpec (number x) 35).store x.flags,x.ram⟩ _
  rw [pc]
  refine Cert.jcc32 ip200a38 0x2096d0 0x200a3e (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds 4 (StatusFlags.ofRFLAGS ((cmpSpec (number x) 35).store x.flags))
    then (0x2096d0 : Addr) else 0x200a3e) = _
  have zf : condHolds 4 (cmpSpec (number x) 35) = (number x == 35) := cmpSpec_ZF _ _
  simp only [StatusFlags.ofRFLAGS_store,zf,beq_iff_eq]

theorem Handler.service_input (h : Handler x n ret y) (call : Caller 0 ret x)
    (nr : n = 35 ∨ n = 36) :
    Cert 2 y (fun z => z.pc = (if number x = 35 then 0x2096d0 else 0x200a3e) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  have pc : y.pc = 0x200a30 := by rw [h.pc]; rcases nr with rfl | rfl <;> rfl
  have ptr := (h.keep 7 (by decide) (by decide)).trans (call.proc.trans ((proc_zero 0).mpr rfl))
  have path := SysTransition.service_input pc ptr
  rw [h.saved_number call] at path
  exact path

end Kernel.Proofs.Direct.SlotModel.SysTransition
