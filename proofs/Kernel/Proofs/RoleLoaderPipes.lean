import Kernel.Proofs.RoleLoaderFields

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev fd (i : Fin 16) (d : Fin 32) := Transport.fdAddr KernelLinkMap.pinned i d

def fdValue (index : Nat) : BitVec 32 :=
  if index = 0 then 0 else BitVec.ofNat 32 (0x20000 + index)

def putFD (m : Ram) (a : Addr) (index : Nat) : Ram :=
  memStore (memStore m a (BitVec.ofNat 16 (index+1))) (a+2) 2#8

def DescriptorArea (p : Addr) : Prop :=
  ∃ i : Fin 16, ∃ d : Fin 32, Window (fd i d).toNat 4 p

def Descriptors (m : Ram) (n : Nat) : Prop :=
  ∀ i : Fin 16, ∀ d : Fin 32,
    let e := Transport.endpoint i.val d.val
    memLoad m (fd i d) 32 = fdValue (if e ≤ n then e else 0)

variable {m t : Ram} {n : Nat} {i j : Fin 16} {d f : Fin 32} {a : Addr}

theorem fd_nat (i : Fin 16) (d : Fin 32) :
    (fd i d).toNat = 0x20d210 + 912*i.val + (776 + 4*d.val) := by
  change (proc i + BitVec.ofNat 64 (776 + 4*d.val)).toNat = _
  have := proc_nat i
  rw [addr_sum _ _ (by omega),proc_nat]

theorem fd_inside (i : Fin 16) (d : Fin 32) :
    Inside DescriptorArea (fd i d) 4 := by
  have := fd_nat i d
  exact ⟨by omega,by omega,fun p lo hi => ⟨i,d,lo,hi⟩⟩

theorem fd_disjoint (ne : ¬ (i = j ∧ d = f)) :
    Separate (fd i d) 4 (fd j f) 4 := by
  unfold Separate
  rw [fd_nat,fd_nat]
  omega

theorem putFD_frame (m : Ram) (n : Nat) (bound : a.toNat + 4 ≤ 2^64) :
    Frame (fun p => ¬ Window a.toNat 4 p) m (putFD m a n) := by
  have eq : (a+2).toNat = a.toNat + 2 := addr_sum a 2 (by omega)
  unfold putFD
  refine Frame.afterWrite _ _ _ ?_ (by omega) ?_
  · refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
    intro p hp lo hi
    apply hp
    unfold Window
    omega
  · intro p hp lo hi
    apply hp
    unfold Window
    omega

theorem putFD_read (empty : memLoad m a 32 = 0) (hn : n < 8) :
    memLoad (putFD m a n) a 32 = fdValue (n+1) := by
  have last : (peek m (a + 3)).getD 0 = 0 := by
    have h := storedByte_memLoad (n := 32) m a 3 (by decide)
    rw [empty] at h
    exact h.symm
  have digits : ∀ u : Fin 8, let w := BitVec.ofNat 16 (u.val+1)
      let v := fdValue (u.val+1)
      storedByte w 0 = storedByte v 0 ∧ storedByte w 1 = storedByte v 1 ∧
      (2 : UInt8) = storedByte v 2 ∧ (0 : UInt8) = storedByte v 3 := by decide
  obtain ⟨b0,b1,b2,b3⟩ := digits ⟨n,hn⟩
  have writes : putFD m a n =
      let w := BitVec.ofNat 16 (n+1)
      let r := PhysicalMemory.write m a (storedByte w 0)
      let r := PhysicalMemory.write r (a+1) (storedByte w 1)
      PhysicalMemory.write r (a+2) 2 := by
    unfold putFD memStore
    rw [show List.range (16/8) = [0,1] by decide,show List.range (8/8) = [0] by decide]
    simp only [List.foldl_cons,List.foldl_nil,BitVec.ofNat_eq_ofNat,BitVec.add_zero]
    rfl
  rw [writes]
  apply memLoad_eq_of_memByte rfl
  intro k hk
  change (peek _ (a + BitVec.ofNat 64 k)).getD 0 = _
  have idx : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases idx with rfl | rfl | rfl | rfl <;>
    simp only [peek_write,BitVec.ofNat_eq_ofNat,BitVec.add_zero,BitVec.add_right_inj,
      BitVec.add_right_eq_self,BitVec.reduceEq,↓reduceIte,Option.getD_some]
  · exact b0
  · exact b1
  · exact b2
  · have ne : a ≠ a+3#64 := fun h => by
      have bad := (BitVec.add_right_eq_self.mp h.symm)
      contradiction
    rw [ite_eq_right ne]
    exact last.trans b3

def handle (n : Nat) : Nat × Nat :=
  match n with
  | 1 => (0,0) | 2 => (2,1) | 3 => (2,0) | 4 => (0,1)
  | 5 => (1,0) | 6 => (2,3) | 7 => (2,2) | 8 => (1,1)
  | _ => (0,0)

theorem endpoint_handle {s d : Nat} (pos : Transport.endpoint s d = n+1) :
    handle (n+1) = (s,d) := by
  rw [← pos]
  unfold Transport.endpoint at pos ⊢
  split at pos <;> first | rfl | omega

theorem endpoint_bound (s d : Nat) : Transport.endpoint s d ≤ 8 := by
  unfold Transport.endpoint
  split <;> decide

theorem Descriptors.empty (h : ∀ i d, memLoad m (fd i d) 32 = 0) : Descriptors m 0 := by
  intro i d
  dsimp only
  rw [h]
  split
  · rename_i hz
    rw [Nat.eq_zero_of_le_zero hz]
    rfl
  · rfl

theorem Descriptors.frame (h : Descriptors m n) (hf : Frame DescriptorArea m t) :
    Descriptors t n := by
  intro i d
  rw [hf.load (fd_inside i d)]
  exact h i d

theorem Descriptors.put (h : Descriptors m n) (hn : n < 8)
    (target : Transport.endpoint i.val d.val = n+1) :
    Descriptors (putFD m (fd i d) n) (n+1) := by
  intro j f
  dsimp only
  by_cases same : i = j ∧ d = f
  · obtain ⟨rfl,rfl⟩ := same
    have zero := h i d
    dsimp only at zero
    rw [target,ite_eq_right (by omega)] at zero
    rw [target,ite_eq_left (Nat.le_refl _)]
    exact putFD_read zero hn
  · have diff : Transport.endpoint j.val f.val ≠ n+1 := by
      intro eq
      have pair := (endpoint_handle target).symm.trans (endpoint_handle eq)
      exact same ⟨Fin.ext (congrArg Prod.fst pair),Fin.ext (congrArg Prod.snd pair)⟩
    obtain ⟨bound,_,sep⟩ := fd_disjoint same
    have hf := putFD_frame m n bound
    have goal : Inside (fun p => ¬ Window (fd i d).toNat 4 p) (fd j f) 4 := by
      have inside := fd_inside j f
      refine ⟨inside.1,inside.2.1,?_⟩
      intro p lo hi
      unfold Window
      omega
    rw [hf.load goal]
    simp only [show Transport.endpoint j.val f.val ≤ n+1 ↔
      Transport.endpoint j.val f.val ≤ n by omega]
    exact h j f

theorem Descriptors.final (h : Descriptors m 8) (i : Fin 16) (d : Fin 32) :
    let n := Transport.endpoint i.val d.val
    ramReadU32 m (fd i d) = if n = 0 then 0 else (0x20000+n).toUInt32 := by
  have val := h i d
  dsimp only at val ⊢
  rw [ite_eq_left (endpoint_bound _ _)] at val
  apply UInt32.toBitVec_inj.mp
  change (field m i (776+4*d.val)).toBitVec = _
  rw [field_read m i (by omega)]
  change memLoad m (fd i d) 32 = _
  rw [val,fdValue]
  split <;> rfl

end Kernel.Proofs.Direct.RoleLoader
