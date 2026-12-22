import Kernel.Proofs.ServiceOpen
import Kernel.Proofs.World

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m}
  {c : DmaCause} {xs ys : List Nat} {a n : Nat}

def Burst (s t : Kernel.Proofs.Checked.Ena.Step cfg m) (c : DmaCause) (xs : List Nat) : Prop :=
  ∃ ws, t.journal = s.journal ++ ws ∧
    ws.map (fun x => x.addr.toNat) = xs ∧ ∀ w ∈ ws, w.cause = c

theorem Burst.refl (s : Kernel.Proofs.Checked.Ena.Step cfg m) (c : DmaCause) : Burst s s c [] :=
  ⟨[],(List.append_nil _).symm,rfl,by simp⟩

theorem Burst.trans (h : Burst s t c xs) (g : Burst t u c ys) : Burst s u c (xs ++ ys) := by
  obtain ⟨as,ha,eq,ca⟩ := h
  obtain ⟨bs,hb,eq',cb⟩ := g
  refine ⟨as ++ bs,by rw [hb,ha,List.append_assoc],by rw [List.map_append,eq,eq'],?_⟩
  intro w hw
  exact (List.mem_append.mp hw).elim (ca w) (cb w)

def Target (cfg : Ena.Config) (a : Nat) : Prop :=
  a < 2^64 ∧ cfg.deviceWritable (BitVec.ofNat 64 a)

theorem target (dma : cfg.dma = c6iMetalLayout.nicDma)
    (ha : (0x1602000 ≤ a ∧ a < 0x1602800) ∨ (0x1603000 ≤ a ∧ a < 0x1603800) ∨
      (0x1607000 ≤ a ∧ a < 0x1607400)) : Target cfg a := by
  have hi : a < 2^64 := by omega
  refine ⟨hi,.inl ?_⟩
  rw [dma]
  unfold PhysRange.contains
  rw [addr_nat hi]
  change 0x1600000 ≤ a ∧ a < 0x1a00000
  omega

theorem target_bar {i : Nat} (hi : i < barSize) :
    Target cfg (cfg.mmioBase.toNat + i) := by
  have h := cfg.inPciHole.2
  change cfg.mmioBase.toNat + 8192 ≤ 0xa8002000 at h
  change i < 8192 at hi
  have lt : cfg.mmioBase.toNat + i < 2^64 := by omega
  refine ⟨lt,.inr ?_⟩
  unfold Config.bar0Range PhysRange.contains
  rw [addr_nat lt]
  change cfg.mmioBase.toNat ≤ cfg.mmioBase.toNat+i ∧
    cfg.mmioBase.toNat+i < cfg.mmioBase.toNat+8192
  omega

structure Stored (s t : Kernel.Proofs.Checked.Ena.Step cfg m) (c : DmaCause) (xs : List Nat) : Prop where
  log : Burst s t c xs
  nic : t.nic = s.nic
  tx : t.txFrames = s.txFrames

theorem Stored.trans (h : Stored s t c xs) (g : Stored t u c ys) :
    Stored s u c (xs ++ ys) :=
  ⟨h.log.trans g.log,g.nic.trans h.nic,g.tx.trans h.tx⟩

theorem stored_byte (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : UInt8) (c : DmaCause) (ha : Target cfg a) :
    Stored s (putByte s a v c) c [a] := by
  dsimp only [putByte]
  rw [dite_eq_left ha.2]
  refine ⟨⟨[⟨c,BitVec.ofNat 64 a,v⟩],?_,?_,?_⟩,rfl,rfl⟩
  · simp only [Kernel.Proofs.Checked.Ena.Step.journal,List.reverse_cons]
  · simp only [List.map_cons,List.map_nil,addr_nat ha.1]
  · simp

private theorem stored_block (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Nat → UInt8) (c : DmaCause)
    (ok : ∀ i < n, Target cfg (a+i)) :
    Stored s ((List.range n).foldl (fun t i => putByte t (a+i) (v i) c) s) c
      ((List.range n).map (a + ·)) := by
  induction n with
  | zero => exact ⟨.refl _ _,rfl,rfl⟩
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append]
    exact (ih (fun i hi => ok i (by omega))).trans
      (stored_byte _ _ _ (ok n (by omega)))

theorem stored_field (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : Nat) (c : DmaCause)
    (ok : ∀ i < n, Target cfg (a+i)) :
    Stored s (putField s a n v c) c ((List.range n).map (a + ·)) :=
  stored_block s (fun i => (v >>> (8 * i)).toUInt8) c ok

theorem stored_bytes (s : Kernel.Proofs.Checked.Ena.Step cfg m) (v : ByteArray) (c : DmaCause)
    (ok : ∀ i < v.size, Target cfg (a+i)) :
    Stored s (putBytes s a v c) c ((List.range v.size).map (a + ·)) :=
  stored_block s (fun i => v[i]!) c ok

end Kernel.Proofs.Direct.DmaRun
