import Kernel.Proofs.UserImageRunPageExit
import Kernel.Proofs.HighCertSites

namespace Kernel.Proofs.Direct.UserImage.Page
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open HighCert (Track Dma)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {s ret dst d src a : Addr} {x y : View} {i : Nat}
variable {D : Addr → Prop} {J : Addr → UInt8 → Prop}

theorem off_dma (h : BusMemory.High src a 4096) (hi : i < 512)
    (j : Nat) (hj : j < 8) (dma : Dma (offset a i + bump j)) : D (offset a i + bump j) := by
  rw [offset_add] at dma
  have low : 2^32 ≤ (a + bump (8*i+j)).toNat := (h.byte (by omega)).1
  unfold Dma at dma
  omega

theorem Loop.log (h : Caller s ret dst d src a x) (hi : i < 512) (l : Loop s dst d src a x i y)
    {p : Addr} {v : UInt8}
    (mem : (p,v) ∈ (Write.store (offset d i) (memLoad y.ram (offset a i) 64)).journal) :
    ∃ k < 4096, p = d + bump k ∧ peek x.ram (a + bump k) = some v := by
  obtain ⟨j,hj,rfl,rfl⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
  refine ⟨8*i+j,by omega,offset_add d i j,?_⟩
  rw [storedByte_memLoad _ _ j hj]
  change _ = some ((peek y.ram (offset a i + bump j)).getD 0)
  rw [l.read h hi j hj]
  have present := (h.backed (8*i+j) (by omega)).1
  cases e : peek x.ram (a + bump (8*i+j)) with
  | none => rw [e] at present; contradiction
  | some _ => rfl

theorem cycle (h : Caller s ret dst d src a x)
    (log : ∀ k, k < 4096 → ∀ v, peek x.ram (a + bump k) = some v → J (d + bump k) v)
    (hi : i < 512) (l : Loop s dst d src a x i y) : Track D J 5 y (Loop s dst d src a x (i+1)) := by
  have pc : y.pc = 0x206fd0 := l.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have rd : HighCert.Read y.ram (offset src i) (offset a i) 8 :=
    ⟨.inl (h.source.sub (8*i) 8 (by omega)), fun j hj => (l.backed h hi j hj).1⟩
  have wr : HighCert.Store y.ram (offset dst i) (offset d i) 8 :=
    ⟨.inl (h.dest.sub (8*i) 8 (by omega)), fun j hj => (l.backed h hi j hj).2⟩
  apply Track.atPc pc
  refine Track.memory (HighCert.ip206fd0 _ (off_dma h.source hi)) rfl ?_ ?_ fun _ => ?_
  · change HighCert.Read y.ram (y.regs[0] + (y.regs[2] <<< 3) + 0#64) (offset a i) 8
    rw [l.source,l.index,scaled,BitVec.add_zero]
    exact rd
  · intro _ _ _ mem
    exact False.elim (List.not_mem_nil mem)
  refine Track.memory (HighCert.ip206fd4 _ (off_dma h.dest hi)) rfl ?_ ?_ fun _ => ?_
  all_goals simp only [HighCert.Form.store64,HighCert.Form.load64]
  all_goals direct_wide
  · rw [l.dest,l.index,scaled]
    exact wr
  · intro _ p v mem _
    change (p,v) ∈ (Write.store (offset d i) (memLoad y.ram (offset a i) 64)).journal at mem
    obtain ⟨k,hk,rfl,eq⟩ := l.log h hi mem
    exact log k hk _ eq
  apply Track.ofDirect
  change Cert 3 ⟨0x206fd8, Vector.set y.regs 6 (memLoad y.ram (offset a i) 64),
    y.flags,write d a i y.ram⟩ _
  apply l.tail h hi rfl _ rfl
  intro j hj free
  have ne : 6 ≠ j := fun e => free (by simp [e])
  simp [ne]

theorem kcopy_page (h : Caller s ret dst d src a x)
    (log : ∀ k, k < 4096 → ∀ v, peek x.ram (a + bump k) = some v → J (d + bump k) v) :
    Track D J 2577 x (Post s ret d a x) := by
  refine (Track.ofDirect (enter h)).bind (k := 2562) fun y entry => ?_
  have body : Track D J (5*512) y (Loop s dst d src a x 512) :=
    Track.iterate (Loop s dst d src a x) (fun hi => cycle h log hi) 512 rfl entry.start
  exact body.bind (k := 2) fun _ l => Track.ofDirect (restore h l)

end Kernel.Proofs.Direct.UserImage.Page
