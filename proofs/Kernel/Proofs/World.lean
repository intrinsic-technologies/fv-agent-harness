import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.Memory
import Kernel.Spec.PinnedKernel

noncomputable section

namespace Kernel.Proofs.Direct

open X86.Machine Kernel.Spec.Layout Kernel.Spec.Elf Kernel.Spec.PacketFilter
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Platform
open Kernel.Spec.PinnedKernel
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev pin [NetworkConfig] := Kernel.Proofs.selectedKernel

def valid (w : InitialWorld) := w.ValidFor c6iMetalLayout w.netCfg

instance {L : LayoutConfig} {cfg : FilterConfig} {w : InitialWorld} :
    CoeHead (w.ValidFor L cfg) (valid w) where
  coe h := by
    have hl : L = c6iMetalLayout := h.2.1.symm.trans h.1.layoutIsC6iMetal
    subst L
    exact ⟨h.1, h.2.1, by rw [h.2.2.1]; rfl, h.2.2.2⟩

variable {w : InitialWorld}

theorem nic_addr (hw : valid w) : w.nicMmioBase = 0xa8000000#64 := by
  obtain ⟨_, h, h'⟩ := hw.1.nicMmioBaseValid
  change 0xa8000000 ≤ w.nicMmioBase.toNat at h
  change w.nicMmioBase.toNat + 8192 ≤ 0xa8002000 at h'
  apply BitVec.eq_of_toNat_eq
  change w.nicMmioBase.toNat = 0xa8000000
  omega

theorem sole_regular {L : LayoutConfig} {cfg : FilterConfig} (hw : w.ValidFor L cfg)
    {m : InodeMeta} (hm : m ∈ w.inodes) (h : m.isDir = false) :
    m.id = 3 ∧ m.physBase = L.ramfsPool.base ∧ m.size = bootSecretKeyLen w := by
  obtain ⟨n, _, hn⟩ := hw.2.2.2
  rw [hn] at hm
  simp only [bootRamfsInodes, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · contradiction
  · contradiction
  · unfold bootSecretKeyLen
    rw [hn]
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

theorem regular_id {L : LayoutConfig} {cfg : FilterConfig} (hw : w.ValidFor L cfg)
    {id : InodeId} {m : InodeMeta} (hf : w.findInode id = some m) (h : m.isDir = false) :
    id = 3 := by
  have hm := List.mem_of_find?_eq_some hf
  have he : (m.id == id) = true := List.find?_some (p := fun j : InodeMeta => j.id == id) hf
  exact (eq_of_beq he).symm.trans (sole_regular hw hm h).1

theorem protected_iff {L : LayoutConfig} {cfg : FilterConfig} (hw : w.ValidFor L cfg)
    {id : InodeId} : ProtectedFile w id ↔ id = 3 := by
  constructor
  · rintro ⟨m, hf, h, _⟩
    exact regular_id hw hf h
  · rintro rfl
    exact hostKey_is_protected hw

theorem key_length (hw : valid w) :
    bootSecretKeyLen w = (w.payload 3).size ∧ bootSecretKeyLen w ≤ 0x800000 ∧
    w.inodes = bootRamfsInodes c6iMetalLayout (bootSecretKeyLen w) := by
  obtain ⟨n, bound, hn⟩ := hw.2.2.2
  let m : InodeMeta := ⟨3,"/secret/api_token",false,0,0o400,n,c6iMetalLayout.ramfsPool.base⟩
  have hm : m ∈ w.inodes := by
    rw [hn]
    exact .tail _ (.tail _ (.head _))
  have size : (w.payload 3).size = n := (hw.1.regularFilesValid m hm rfl).2.2.2.2
  have he : bootSecretKeyLen w = n := by unfold bootSecretKeyLen; rw [hn]; rfl
  rw [he]
  exact ⟨size.symm, bound, hn⟩

theorem payload_iff (hw : valid w) (id : InodeId) (p : Addr) :
    w.inPayload id p ↔
       id = 3 ∧ 0x100000000 ≤ p.toNat ∧ p.toNat < 0x100000000 + bootSecretKeyLen w := by
  constructor
  · rintro ⟨m, hf, h, hp⟩
    have hm := sole_regular hw (List.mem_of_find?_eq_some hf) h
    refine ⟨regular_id hw hf h, ?_⟩
    unfold InodeMeta.payloadRange at hp
    rw [hm.2.1, hm.2.2] at hp
    exact hp
  · rintro ⟨rfl, hp⟩
    unfold InitialWorld.inPayload InitialWorld.findInode
    rw [(key_length hw).2.2]
    exact ⟨⟨3,"/secret/api_token",false,0,0o400,bootSecretKeyLen w,0x100000000#64⟩,
      rfl, rfl, hp⟩

theorem payload_install (hw : valid w) (r : Ram) :
    installWorldPayloads w r =
      put (put r 0x100000000 (bootSecretKeyLen w) (baByte (w.payload 3)))
        (0x100000000 + bootSecretKeyLen w) ((4096 - bootSecretKeyLen w % 4096) % 4096)
        (fun _ => 0) := by
  unfold installWorldPayloads
  rw [(key_length hw).2.2]
  simp only [bootRamfsInodes, List.foldl_cons, List.foldl_nil, Bool.false_eq_true, ↓reduceIte,
    put, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem payload_frame (hw : valid w) (r : Ram) :
    Frame (fun p => p.toNat < 0x100000000 ∨ 0x100801000 ≤ p.toNat)
      r (installWorldPayloads w r) := by
  have := (key_length hw).2.1
  rw [payload_install hw]
  exact (Frame.block _ _ _ _ (by omega) (by intro p hp; omega)).trans
    (Frame.block _ _ _ _ (by omega) (by intro p hp; omega))

end Kernel.Proofs.Direct
