import Kernel.Proofs.Initial

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Elf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {w v : InitialWorld} {e : PlatformEnv} {b c : PlatformState} {sig : SignalSchedule}

omit [Kernel.Proofs.NetworkConfig] in
theorem shape_length (h : SameShape w v) : bootSecretKeyLen w = bootSecretKeyLen v := by
  unfold bootSecretKeyLen
  rw [h.2.2.2.2.2.2.2.2.1]

omit [Kernel.Proofs.NetworkConfig] in
theorem shape_handoff (h : SameShape w v) : handoffRam w = handoffRam v := by
  unfold handoffRam backing
  rw [h.1,h.2.2.2.2.2.2.2.1]

omit [Kernel.Proofs.NetworkConfig] in
theorem shape_tables (h : SameShape w v) (a : KernelArtifact) :
    installBootTablesAndModules a w = installBootTablesAndModules a v := by
  obtain ⟨hl,_,_,hs,ht,hc,_⟩ := h
  have mods : installBootModules w = installBootModules v := by
    funext base n r
    unfold installBootModules
    rw [hc]
  funext env len r
  unfold installBootTablesAndModules
  rw [mods,hl,hs,ht]

omit [Kernel.Proofs.NetworkConfig] in
theorem shape_regs (h : SameShape w v) (a : KernelArtifact) :
    entryState a w = entryState a v := by
  funext env n m d
  unfold entryState
  rw [h.1,h.2.2.2.2.2.2.2.1]

omit [Kernel.Proofs.NetworkConfig] in
theorem shape_payload (hw : valid w) (hv : valid v) (h : SameShape w v) (r : Ram) :
    AgreeOutside (w.inPayload 3) (installWorldPayloads w r) (installWorldPayloads v r) := by
  intro p hp
  change peek _ _ = peek _ _
  have := (key_length hw).2.1
  have out : ¬ (0x100000000 ≤ p.toNat ∧ p.toNat < 0x100000000 + bootSecretKeyLen w) :=
    fun hin => hp ((payload_iff hw _ _).mpr ⟨rfl,hin⟩)
  rw [payload_install hw,payload_install hv,← shape_length h,
    peek_put _ _ _ _ _ (by omega),peek_put _ _ _ _ _ (by omega),
    peek_put _ _ _ _ _ (by omega),peek_put _ _ _ _ _ (by omega),ite_eq_right out,ite_eq_right out]

theorem shape_installed (hw : valid w) (hv : valid v) (h : SameShape w v) (e : PlatformEnv)
    (r : Ram) : AgreeOutside (w.inPayload 3) (installed w e r) (installed v e r) := by
  unfold installed
  rw [shape_length h,shape_tables h,h.1]
  exact shape_payload hw hv h _

theorem boot_entry_eq (hb : Booted pin w e b) {d : BootNic}
    (hd : bootNic w.layout w.deviceMac w.nicMmioBase (handoffRam w) = some d) :
    b = entryState pin w e (bootSecretKeyLen w) (installed w e d.ram) d.nic := by
  have hl : loadElf64 pin.kernelBytes w.layout.kernelCode d.ram =
      some (loaded d.ram,0x200020#64) := by
    rw [hb.1.1.layoutIsC6iMetal]
    exact load_selected d.ram
  have eq := hb.2.2
  rw [boot_unfold,entry_decompose,hd,Option.bind_some,hl] at eq
  exact Option.some.inj eq.symm

theorem entry_pair {P : Addr → Prop} {r s : Ram} (w : InitialWorld) (e : PlatformEnv)
    (n : Nat) (d : NicState) (h : AgreeOutside P r s) :
    StatesAgreeOutside P (entryState pin w e n r d) (entryState pin w e n s d) :=
  ⟨rfl,rfl,rfl,rfl,rfl,h⟩

theorem boot_pair (hb : Booted pin w e b) (hc : Booted pin v e c) (h : SameShape w v) :
    StatesAgreeOutside (w.inPayload 3) b c := by
  obtain ⟨d,hd,_⟩ := (entry hb).memory
  have hd' : bootNic v.layout v.deviceMac v.nicMmioBase (handoffRam v) = some d := by
    rw [← shape_handoff h,← h.1,← h.2.2.2.2.2.2.1,← h.2.2.1]
    exact hd
  rw [boot_entry_eq hb hd,boot_entry_eq hc hd',shape_regs h,shape_length h]
  exact entry_pair _ _ _ _ (shape_installed hb.1 hc.1 h e d.ram)

omit [Kernel.Proofs.NetworkConfig] in
theorem protected_payload (hw : valid w) :
    (fun p => ∃ id, ProtectedFile w id ∧ w.inPayload id p) = w.inPayload 3 := by
  funext p
  apply propext
  constructor
  · rintro ⟨id,h,hp⟩
    rwa [← (protected_iff hw).mp h]
  · exact fun h => ⟨3,hostKey_is_protected hw,h⟩

end Kernel.Proofs.Direct
