import Harness.Proofs.PipeBufferOffsets

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout X86Proofs
open _root_.JobChannel.Harness Harness.Spec.Runtime
open Low (Word)
variable {d e : Pipe} {j : Journal} {r : KernelRun} {k n i t : Nat} {m m' : Ram}
  {p a x : Word} {v : BitVec n}
open Low (stage Reached reg lo num stride Ordinary)
variable {root q : Word} {l u : Nat} {b : UInt8} {data : Bytes}

def Region (d : Pipe) (x : Word) :=
  ((base d).toNat + 12 ≤ x.toNat ∧ x.toNat < (base d).toNat + 4120) ∨
  (0x629980 ≤ x.toNat ∧ x.toNat < 0x629980 + chunkMax)

def Area (m : Ram) (d : Pipe) :=
  ∀ x, Region d x → (m[x]?).isSome

theorem Region.bounds (h : Region d x) : 4096 ≤ x.toNat ∧ x.toNat < 0x1600000 := by
  have bound := baseLow d
  have linked := baseVal d
  unfold Region chunkMax at h
  omega

theorem Area.move (h : Area m d) (eq : Below m' m) : Area m' d := by
  intro x hx
  rw [eq x hx.bounds.2]
  exact h x hx

theorem Area.store (h : Area (r.state k).cpu.external d) (s : After r k p v) :
    Area (r.state (k+1)).cpu.external d := by
  intro x hx
  rw [s x hx.bounds.2]
  exact memStore_isSome _ _ _ _ (h x hx)

theorem Area.stage (h : Area (r.state k).cpu.external d) :
    Area (Low.stage r k).external.ram d := by rw [Low.stage_ram]; exact h

theorem Area.writable (h : Area m d)
    (lo : 4096 ≤ p.toNat) (hi : p.toNat + n ≤ 0x1600000)
    (inside : ∀ i < n, Region d (p + BitVec.ofNat 64 i)) :
    Low.Writable m p n := by
  refine ⟨⟨lo,Nat.le_trans hi (by decide),fun i lt => h _ (inside i lt)⟩,?_⟩
  intro i lt overlap
  have bd : 0x1600000 ≤ c6iMetalLayout.pageTables.base.toNat := by decide
  exact Nat.not_lt_of_ge (Nat.le_trans bd overlap.1) (inside i lt).bounds.2

theorem Area.cell (h : Area m d) (hi : i < chunkMax) : Low.Writable m (cell d i) 1 := by
  have eq := cellVal d hi
  have a := baseLow d
  have b := baseVal d
  unfold chunkMax at hi
  apply h.writable (by omega) (by omega)
  intro j lt
  left
  rw [small_add (by omega)]
  omega

theorem Area.scratch (h : Area m d) (hi : i < chunkMax) : Low.Writable m (scratch i) 1 := by
  have eq := scratchVal hi
  unfold chunkMax at hi
  apply h.writable (by omega) (by omega)
  intro j lt
  right
  rw [small_add (by omega)]
  unfold chunkMax
  omega

theorem Area.head (h : Area m d) : Low.Writable m (base d + 12) 4 := by
  have eq := headVal d
  have a := baseLow d
  have b := baseVal d
  apply h.writable (by omega) (by omega)
  intro j lt
  left
  rw [small_add (by omega)]
  omega

theorem Area.count (h : Area m d) : Low.Writable m (base d + 16) 4 := by
  have eq := countVal d
  have a := baseLow d
  have b := baseVal d
  apply h.writable (by omega) (by omega)
  intro j lt
  left
  rw [small_add (by omega)]
  omega

end JobChannel.HTTPS.Agent.Pipes
