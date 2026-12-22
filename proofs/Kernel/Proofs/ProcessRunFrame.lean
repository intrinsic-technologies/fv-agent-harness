import Kernel.Proofs.ProcessRunRoles
import Kernel.Proofs.Device

namespace Kernel.Proofs.Direct.ProcessRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Statement
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def RoleBytes (p : Addr) := ∃ i : Fin 16, Window (0x20d210 + 912 * i.val + 688) 28 p

variable {b c : PlatformState} {i j : Fin 16} {off : Nat} {m n : Ram}

theorem role_workspace {p : Addr} (hp : RoleBytes p) : Workspace p := by
  obtain ⟨i,h⟩ := hp
  unfold Window at h
  exact .inl ⟨by omega,by omega⟩

theorem role_inside (i : Fin 16) (lo : 688 ≤ off) (hi : off ≤ 712) :
    Inside RoleBytes (fieldAddr i off) 4 := by
  unfold Inside
  rw [field_nat i (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => ⟨i,by unfold Window; constructor <;> omega⟩⟩

theorem role_after_service {w : InitialWorld} {e : PlatformEnv} {o : StepObs}
    (hw : valid w) (step : Kernel.Proofs.Checked.Platform.step e b = .next c o) (ret : retiredMemory e b = some m)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase) :
    Frame RoleBytes m c.cpu.external :=
  device_frame_on step ret dma bar fun _ hp hn => Workspace.device hw hn (role_workspace hp)

theorem role_read (frame : Frame RoleBytes m c.cpu.external)
    (i : Fin 16) (lo : 688 ≤ off) (hi : off ≤ 712) :
    (field c i off).toBitVec = memLoad m (fieldAddr i off) 32 :=
  (field_load c i (by omega)).symm.trans (frame.load (role_inside i lo hi))

def FieldEq (b c : PlatformState) (i : Fin 16) (off : Nat) :=
  field c i off = field b i off

theorem role_eq (frame : Frame RoleBytes b.cpu.external c.cpu.external)
    (i : Fin 16) (lo : 688 ≤ off) (hi : off ≤ 712) : FieldEq b c i off :=
  UInt32.toBitVec_inj.mp ((role_read frame i lo hi).trans (field_load b i (by omega)))

theorem same_fields (eq : ∀ t, 692 ≤ t → t ≤ 712 → FieldEq b c i t) :
    SameIdentity b c i :=
  ⟨eq _ (by decide) (by decide),fun _ => eq _ (by decide) (by decide),
   eq _ (by decide) (by decide),eq _ (by decide) (by decide),
   eq _ (by decide) (by decide),eq _ (by decide) (by decide)⟩

theorem live_before (state : FieldEq b c i lm.procStateOff) (now : live lm c i) :
    live lm b i := by
  unfold FieldEq field at state
  unfold live at now
  rw [state] at now
  exact now

theorem RoleStep.frame (frame : Frame RoleBytes b.cpu.external c.cpu.external) :
    RoleStep b c := by
  intro slot now
  exact .inl ⟨live_before (role_eq frame slot (by decide) (by decide)) now,
    same_fields (fun _ lo hi => role_eq frame slot (by omega) hi)⟩

theorem GetpidPost.nonblocking {rs : Regs} {fl : Addr} {pid : BitVec 32} {x : View}
    (h : GetpidPost rs fl m pid x) : x.regs[0] ≠ 0x4000000000000000 := by
  rw [h.result,Ne,addr_eq]
  simp only [BitVec.toNat_setWidth]
  change ¬ pid.toNat % 2^64 = 0x4000000000000000
  have := pid.isLt
  rw [Nat.mod_eq_of_lt (by omega : pid.toNat < 2^64)]
  omega

end Kernel.Proofs.Direct.ProcessRun
