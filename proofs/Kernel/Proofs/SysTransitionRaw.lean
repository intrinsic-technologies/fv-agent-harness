import Kernel.Proofs.SysTransitionPermission

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {i : Fin 16} {x y : View} {ret : Addr}

def Permitted (i : Fin 16) (x : View) : Prop :=
  i = 0 ∧ memLoad x.ram 0x20d1f0 32 = 0 ∧ memLoad x.ram 0x20d4c0 32 = 1 ∧
    memLoad x.ram 0x20d4d0 32 ≠ 0

instance (i : Fin 16) (x : View) : Decidable (Permitted i x) := by
  unfold Permitted
  infer_instance

theorem reload_service (call : Caller 0 ret x) (h : Selected 0x2084c9 x y) :
    Cert 1 y (Selected 0x2084ce x) := by
  have ptr := call.proc.trans ((proc_zero 0).mpr rfl)
  apply Cert.atPc h.pc
  slot_step ip2084c9 with []
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_,h.mem⟩,?_,?_,?_⟩,rfl,?_⟩
  · simp [h.sp]
  · simp [ptr]
  · intro j hj keep
    by_cases arg : j = 7
    · subst j; simp [ptr]
    · simp [Ne.symm arg,h.preserved j hj keep]
  · simp [h.first]
  · simp [h.second]
  · simp [h.third]
  · simp [h.nr]

theorem raw_branch (nr : Addr) (raw : nr = 34 ∨ nr = 35) :
    Route 0x2084ce (popSite nr.toNat) nr 2 := by
  apply compare_short (taken := 0x2084fe) (fall := 0x2084d4) ip2084ce ip2084d2
    (by decide) (by decide) (by decide) (by decide)
  rcases raw with rfl|rfl <;> decide +kernel

theorem raw_allowed (call : Caller i ret x) (nr : number x = 34 ∨ number x = 35)
    (allow : Permitted i x) : Cert 33 x (Handler x (number x).toNat ret) := by
  obtain ⟨rfl,current,state,net⟩ := allow
  have pass := check_cap call nr current state
  rw [ite_eq_right net] at pass
  apply Cert.bind (m := 5) pass
  rintro y ⟨h,_⟩
  apply Cert.bind (m := 4) (reload_service call h)
  intro z hz
  apply Cert.bind (m := 2) (hz.travel (raw_branch _ nr))
  intro u hu
  refine call_handler call hu.toArgs ?_ ?_ hu.pc
  · intro mmapNr
    rw [mmapNr] at nr
    exact absurd nr (by decide)
  · rcases nr with eq|eq <;> rw [eq] <;> decide

def Destination (i : Fin 16) (ret : Addr) (x : View) : View → Prop :=
  if (number x).toNat < 34 then Handler x (number x).toNat ret
  else if 37 ≤ (number x).toNat then Rejected x ret noSys
  else if Permitted i x then Handler x (number x).toNat ret
  else Rejected x ret denied

end Kernel.Proofs.Direct.SlotModel.SysTransition
