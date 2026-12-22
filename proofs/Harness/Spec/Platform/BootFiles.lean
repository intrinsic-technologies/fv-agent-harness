import Harness.Spec.Platform.BootTables

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.Device
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Statement

namespace Boot
variable {w : InitialWorld} {a p : BitVec 64} {m : Ram} {val : Option UInt8}

theorem outside {x : UInt8} (ne : a ≠ p) (h : Holds a val m) :
    Holds a val (PhysicalMemory.write m p x) := by
  simpa only [Holds,PhysicalMemory.write,Std.ExtHashMap.getElem?_insert,
    beq_iff_eq,Ne.symm ne,ite_false] using h

theorem payloads [deployment : Harness.Spec.Deployment] (hw : w.ValidFor c6iMetalLayout deployment.destination.filter)
    (ha : a.toNat < 0x100000000) (h : Holds a val m) :
    Holds a val (installWorldPayloads w m) := by
  unfold installWorldPayloads
  apply keep_list _ h
  intro r file mem prev
  dsimp only
  split
  · exact prev
  · rename_i reg
    obtain ⟨size,_,low,high,_⟩ := hw.1.regularFilesValid file mem (by simpa using reg)
    rw [hw.2.1] at low high
    change 0x100000000 ≤ file.physBase.toNat at low
    change file.physBase.toNat + ((file.size + 4095) / 4096) * 4096 ≤ 47 * 2^30 at high
    have safe (n : Nat) (hn : n < file.size + 4096) :
        a ≠ file.physBase + BitVec.ofNat 64 n := by
      intro eq
      rw [eq,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at ha
      omega
    refine keep_fold (fun i hi _ => outside (safe _ ?_)) ?_
    · omega
    · exact keep_fold (fun i hi _ => outside (safe _ (by omega))) prev

def separate (a : BitVec 64) := a.toNat < 0x1a00000 ∨ 0x21a00000 ≤ a.toNat

private theorem pt8 {x : UInt8} (ha : separate a)
    (hp : 0x1a00000 ≤ p.toNat ∧ p.toNat < 0x21a00000)
    (h : Holds a val m) : Holds a val (PhysicalMemory.write m p x) := by
  refine outside ?_ h
  intro eq
  subst a
  unfold separate at ha
  omega

private theorem pt16 {x : UInt16} (ha : separate a)
    (hp : 0x1a00000 ≤ p.toNat ∧ p.toNat + 2 ≤ 0x21a00000)
    (h : Holds a val m) : Holds a val (ramWriteU16 m p x) := by
  refine pt8 ha ?_ (pt8 ha (by omega) h)
  erw [plus (p := p) (n := 1) (by omega)]
  omega

private theorem pt32 {x : UInt32} (ha : separate a)
    (hp : 0x1a00000 ≤ p.toNat ∧ p.toNat + 4 ≤ 0x21a00000)
    (h : Holds a val m) : Holds a val (ramWriteU32 m p x) := by
  refine pt16 ha ?_ (pt16 ha (by omega) h)
  erw [plus (p := p) (n := 2) (by omega)]
  omega

private theorem pt64 {x : BitVec 64} (ha : separate a)
    (hp : 0x1a00000 ≤ p.toNat ∧ p.toNat + 8 ≤ 0x21a00000)
    (h : Holds a val m) : Holds a val (ramWriteU64 m p x) := by
  refine pt32 ha ?_ (pt32 ha (by omega) h)
  erw [plus (p := p) (n := 4) (by omega)]
  omega

private theorem cells {i n : Nat} (hi : i < n) {start : Nat}
    (low : 0x1a00000 ≤ p.toNat) (cap : p.toNat + start + 8*n ≤ 0x21a00000) :
    0x1a00000 ≤ (p + BitVec.ofNat 64 (start+8*i)).toNat ∧
      (p + BitVec.ofNat 64 (start+8*i)).toNat + 8 ≤ 0x21a00000 := by
  rw [plus (by omega)]
  omega

private theorem plain {i n : Nat} (hi : i < n)
    (low : 0x1a00000 ≤ p.toNat) (cap : p.toNat + 8*n ≤ 0x21a00000) :
    0x1a00000 ≤ (p + BitVec.ofNat 64 (8*i)).toNat ∧
      (p + BitVec.ofNat 64 (8*i)).toNat + 8 ≤ 0x21a00000 := by
  simpa only [Nat.zero_add] using cells (p := p) (start := 0) hi low cap

theorem pagingFor (l : LayoutConfig)
    (base : l.pageTables.base.toNat = 0x1a00000) (pml : l.kernelPml4.toNat = 0x1a00000)
    (ha : separate a) (h : Holds a val m) :
    Holds a val (installBootPageTables l m) := by
  have ok (d : Nat) (hd : d ≤ 0x800000) :
      (l.pageTables.base + BitVec.ofNat 64 d).toNat = 0x1a00000 + d := by
    rw [plus (by omega), base]
  have low := ok 0x1000 (by decide)
  have pd := ok 0x4000 (by decide)
  have pt := ok 0x10000 (by decide)
  have top := ok 0x2000 (by decide)
  have dir := ok 0x700000 (by decide)
  have entries := ok 0x800000 (by decide)
  unfold installBootPageTables
  dsimp only
  refine keep_fold ?_ ?_
  · intro i lt m' hold
    refine pt64 ha ?_ hold
    apply plain lt <;> omega
  refine keep_fold ?_ ?_
  · intro i lt m' hold
    refine pt64 ha ?_ hold
    apply cells lt <;> omega
  refine keep_fold ?_ ?_
  · intro i lt m' hold
    refine pt64 ha ?_ hold
    rw [plus (by omega)]
    omega
  refine pt64 ha ?_ ?_
  · rw [plus (by omega)]
    omega
  refine keep_fold ?_ ?_
  · intro i lt m' hold
    refine pt64 ha ?_ hold
    apply plain lt <;> omega
  refine keep_fold ?_ ?_
  · intro i lt m' hold
    refine pt64 ha ?_ hold
    apply plain lt <;> omega
  refine keep_fold ?_ ?_
  · intro i lt m' hold
    refine pt64 ha ?_ hold
    apply plain lt <;> omega
  refine pt64 ha (by omega) ?_
  unfold zeroPhysRange
  refine keep_fold (fun i hi _ => pt8 ha ?_) h
  change i < 0x9000 at hi
  change 0x1a00000 ≤ (l.pageTables.base + BitVec.ofNat 64 i).toNat ∧
    (l.pageTables.base + BitVec.ofNat 64 i).toNat < 0x21a00000
  rw [plus (by omega)]
  omega

theorem paging (ha : separate a) (h : Holds a val m) :
    Holds a val (installBootPageTables c6iMetalLayout m) :=
  pagingFor c6iMetalLayout rfl rfl ha h

end Boot
end JobChannel.HTTPS.Agent.Device
