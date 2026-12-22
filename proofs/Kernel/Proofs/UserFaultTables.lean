import Kernel.Proofs.Descriptors

noncomputable section

namespace Kernel.Proofs.Direct.UserFault

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def ist (v : Fin 32) : Nat := if v.val == 1 then 1 else if v.val == 2 then 2 else 0

def gateWords (v : Fin 32) := encodeIdtGate (Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries v) 8 (ist v)

def gateAddr (v : Fin 32) := 0x1201000#64 + BitVec.ofNat 64 (16 * v.val)

def GateAt (m : Ram) (v : Fin 32) : Prop :=
  WordAt m (gateAddr v) (gateWords v).1 ∧ WordAt m (gateAddr v + 8) (gateWords v).2

structure Installed (m : Ram) : Prop where
  gates : ∀ v, GateAt m v
  ist1 : WordAt m 0x1202024 0x1220000

variable {m n : Ram} {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

theorem gateAddr_nat (v : Fin 32) : (gateAddr v).toNat = 0x1201000 + 16 * v.val :=
  addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)

private theorem keep {a x : Addr} {P : Addr → Prop} (h : WordAt m a x) (f : Frame P m n)
    (bound : a.toNat + 8 ≤ 2^64)
    (sub : ∀ p : Addr, a.toNat ≤ p.toNat → p.toNat < a.toNat + 8 → P p) :
    WordAt n a x := by
  apply h.frame f
  intro i hi
  apply sub <;> rw [addr_sum _ _ (by omega)] <;> omega

private theorem GateAt.transfer {v : Fin 32} {P : Addr → Prop} (h : GateAt m v)
    (f : Frame P m n) (sub : ∀ p : Addr, (gateAddr v).toNat ≤ p.toNat →
      p.toNat < (gateAddr v).toNat + 16 → P p) : GateAt n v := by
  have lo := gateAddr_nat v
  have hi : (gateAddr v + 8).toNat = (gateAddr v).toNat + 8 :=
    addr_sum _ 8 (by omega)
  exact ⟨keep h.1 f (by omega) (fun p l u => sub p l (by omega)),
    keep h.2 f (by omega) (fun p l u => sub p (by omega) (by omega))⟩

theorem Installed.frame (h : Installed m)
    (f : Frame (DescriptorTables c6iMetalLayout).contains m n) : Installed n := by
  change Frame (fun p => 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069) m n at f
  constructor
  · intro v
    have := gateAddr_nat v
    exact (h.gates v).transfer f (by intro p l u; omega)
  · apply keep h.ist1 f (by decide)
    simp only [BitVec.reduceToNat]
    omega

private def put (m : Ram) (v : Fin 32) : Ram :=
  ramWriteU64 (ramWriteU64 m (gateAddr v) (gateWords v).1)
    (gateAddr v + 8) (gateWords v).2

private theorem here (m : Ram) (v : Fin 32) : GateAt (put m v) v := by
  have lo := gateAddr_nat v
  have hi : (gateAddr v + 8).toNat = (gateAddr v).toNat + 8 :=
    addr_sum _ 8 (by omega)
  have apart : Apart (fun p => p.toNat < (gateAddr v + 8).toNat) (gateAddr v + 8) 8 :=
    ⟨by omega, fun _ hp => .inl hp⟩
  exact ⟨keep (written_word _ _ _) (Frame.u64 _ _ apart) (by omega)
    (fun _ _ u => by omega), written_word _ _ _⟩

private theorem elsewhere {v j : Fin 32} (hne : j ≠ v) (h : GateAt m v) :
    GateAt (put m j) v := by
  have ne : j.val ≠ v.val := fun e => hne (Fin.ext e)
  have := gateAddr_nat v
  have := gateAddr_nat j
  have apart : Apart (Outside (gateAddr j).toNat ((gateAddr j).toNat + 16)) (gateAddr j) 16 :=
    outside_apart (Nat.le_refl _) (Nat.le_refl _) (by omega)
  apply h.transfer ((Frame.u64 _ _ (apart.first 8 (by decide))).trans
    (Frame.u64 _ _ (apart.sub 8 8 (by decide) (by decide))))
  intro p l u
  unfold Outside
  omega

private theorem fold (v : Fin 32) (xs : List (Fin 32)) (h : v ∈ xs ∨ GateAt m v) :
    GateAt (xs.foldl put m) v := by
  induction xs generalizing m with
  | nil => exact h.resolve_left (by simp)
  | cons j xs ih =>
    apply ih
    by_cases hj : j = v
    · subst j; exact .inr (here _ _)
    rcases h with h | h
    · exact .inl ((List.mem_cons.mp h).resolve_left (Ne.symm hj))
    · exact .inr (elsewhere hj h)

private def start (m : Ram) : Ram :=
  let words := [0x0000010000000000#64, 0x00af9b000000ffff, 0x00cf93000000ffff,
    0x00cf13000000ffff, 0x00cff3000000ffff, 0x00affb000000ffff,
    encodeBusyTssDescLo 0x1202000, 0]
  let r := (List.range 8).foldl (fun r i =>
    ramWriteU64 r (0x1200000#64 + BitVec.ofNat 64 (8*i)) (words.getD i 0)) m
  (List.finRange 32).foldl put (ramWriteZeros r 0x1201000 4096)

private def middle (m : Ram) : Ram :=
  let r := ramWriteZeros (start m) 0x1202000 104
  ramWriteU64 (ramWriteU64 r 0x1202004 0x1240000) 0x1202024 0x1220000

private theorem in_middle (m : Ram) : Installed (middle m) := by
  refine ⟨fun v => ?_,written_word _ _ _⟩
  have f : Frame (fun p => p.toNat < 0x1202000) (start m) (middle m) := by
    unfold middle
    apply Frame.add64 ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp (by decide))⟩
    apply Frame.add64 ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp (by decide))⟩
    exact Frame.zeros _ ⟨by decide,fun _ hp => .inl hp⟩
  have h : GateAt (start m) v := fold v _ (.inl (List.mem_finRange v))
  have := gateAddr_nat v
  exact h.transfer f (by intro p l u; omega)

theorem tables (m : Ram) : Installed (Descriptors.tables m) := by
  have f : Frame (fun p => p.toNat < 0x120202c) (middle m) (Descriptors.tables m) := by
    unfold Descriptors.tables
    apply Frame.addFold
    · intro i hi r
      have a : Apart (fun p => p.toNat < 0x120202c) 0x1202068 8193 :=
        ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp (by decide))⟩
      exact Frame.write _ _ _ ((a.sub i 1 (by decide) hi).not_mem (by decide))
    apply Frame.add16 ⟨by decide,fun _ hp => .inl (Nat.lt_of_lt_of_le hp (by decide))⟩
    exact Frame.u64 _ _ ⟨by decide,fun _ hp => .inl hp⟩
  constructor
  · intro v
    have := gateAddr_nat v
    exact ((in_middle m).gates v).transfer f (by intro p l u; omega)
  · exact keep (in_middle m).ist1 f (by decide) (fun _ _ u => u)

private theorem below {a : Addr} {n : Nat} (lo : a.toNat + n ≤ 0x1200000) :
    Apart (DescriptorTables c6iMetalLayout).contains a n :=
  ⟨by omega, fun _ hp => .inr (Nat.le_trans lo hp.1)⟩

private theorem above {a : Addr} {n : Nat} (hi : 0x1204069 ≤ a.toNat ∧ a.toNat + n ≤ 2^64) :
    Apart (DescriptorTables c6iMetalLayout).contains a n :=
  ⟨hi.2, fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 hi.1)⟩

private theorem modules (hw : valid w) (k : Nat) (m : Ram) :
    Frame (DescriptorTables c6iMetalLayout).contains m (installBootModules w 0x802000 k m).1 := by
  have hc : Apart (DescriptorTables c6iMetalLayout).contains 0xd00000 w.elfController.size := by
    have size := hw.1.controllerElfValid.2.1
    exact below (show 0xd00000 + w.elfController.size ≤ 0x1200000 by omega)
  unfold installBootModules
  dsimp only
  apply Frame.addZeros (below (by decide))
  apply Frame.add32 (below (by decide))
  apply Frame.add32 (below (by decide))
  apply Frame.addBytes hc
  apply Frame.add32 (below (by decide))
  exact Frame.zeros _ (below (by decide))

variable [Kernel.Proofs.NetworkConfig]

theorem install (hw : valid w) (e : PlatformEnv) (k : Nat) (m : Ram) :
    Installed (installBootTablesAndModules pin w e k m).1 := by
  have hs := hw.1.serviceElfValid.2.1
  have ht := hw.1.toolsElfValid.2.1
  have service : Apart (DescriptorTables c6iMetalLayout).contains 0x900000 w.elfService.size :=
    below (show 0x900000 + w.elfService.size ≤ 0x1200000 by omega)
  have tools : Apart (DescriptorTables c6iMetalLayout).contains 0xb00000 w.elfTools.size :=
    below (show 0xb00000 + w.elfTools.size ≤ 0x1200000 by omega)
  change Installed (installBootTablesAndModules Kernel.Spec.PinnedKernel.pinnedKernel w e k m).1
  apply Installed.frame (tables m)
  unfold installBootTablesAndModules
  rw [hw.1.layoutIsC6iMetal]
  dsimp only
  iterate 6 apply Frame.add32 (below (by decide))
  refine Frame.trans ?_ (modules hw k _)
  iterate 4 apply Frame.add32 (below (by decide))
  apply Frame.addBytes tools
  apply Frame.addBytes service
  apply Frame.add64 (below (by decide))
  apply Frame.addFold
  · intro i hi r
    have params : Apart (DescriptorTables c6iMetalLayout).contains 0x801000 32 := below (by decide)
    exact Frame.write _ _ _ ((params.sub i 1 (by decide) hi).not_mem (by decide))
  apply Frame.addRange (below (by decide))
  apply Frame.add64 (above (by decide))
  exact Frame.zeros _ (above (by decide))

theorem boot (hb : Booted pin w e b) : Installed b.cpu.external := by
  obtain ⟨_, _, _, hr⟩ := (entry hb).memory
  rw [hr, installed, hb.1.1.layoutIsC6iMetal]
  apply Installed.frame (install (w := w) hb.1 e _ _)
  apply Frame.trans ((paging_frame _).mono ?_)
  · exact (payload_frame hb.1 _).mono (fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide)))
  · exact fun _ hp => .inl (Nat.lt_of_lt_of_le hp.2 (by decide))

end Kernel.Proofs.Direct.UserFault
