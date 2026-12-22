import Harness.Proofs.RamfsRmdir

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

variable {slot : Fin 16} {m m' : Ram} {i : Slot}

def label (i : Slot) := node i + num 40
def nameAt (i : Slot) (j : Nat) := label i + num j
def secondName : Word := 0x629540

theorem labelVal (i : Slot) : (label i).toNat = (node i).toNat + 40 := by
  unfold label; rw [field_val _ _ (by decide),node_val]

theorem nameVal (i : Slot) (j : Nat) (h : j ≤ 60) :
    (nameAt i j).toNat = (node i).toNat + 40 + j := by
  have := node_val i; have := i.isLt; have := labelVal i
  unfold nameAt num; rw [Pipes.small_add (by omega),labelVal]

theorem srcVal (j : Nat) (h : j ≤ 60) : (secondName + num j).toNat = 0x629540 + j := by
  unfold num
  have := show secondName.toNat = 0x629540 by rfl
  rw [Pipes.small_add (by omega),this]

theorem nameOffset (i : Slot) (j : Nat) :
    stride i + (num j <<< 0) + 0x222b08 = nameAt i j := by
  rw [BitVec.shiftLeft_zero,BitVec.add_assoc,BitVec.add_comm (num j) (0x222b08 : Word),←BitVec.add_assoc,
    show stride i + 0x222b08 = node i + num 40 from stride_field i 40 (by decide)]
  rfl

def NameFrame (m m' : Ram) (i : Slot) :=
  sameArea m m' 0x20d000 ((node i).toNat + 40) ∧
  sameArea m m' ((node i).toNat + 101) 0x1600000

def PrefixOK (m m' : Ram) (i : Slot) (j : Nat) := NameFrame m m' i ∧
  ∀ a < j, memLoad m (secondName + num a) 8 ≠ 0 ∧
    memLoad m' (nameAt i a) 8 = memLoad m (secondName + num a) 8

theorem PrefixOK.read {j : Nat} (h : PrefixOK m m' i j) (lim : j ≤ 60) :
    memLoad m' (num j + 0x629540) 8 = memLoad m (secondName + num j) 8 := by
  rw [BitVec.add_comm]
  have := node_val i; have := i.isLt; have := srcVal j lim
  exact h.1.2.load (secondName + num j) 8 (by omega) (by omega) (by decide)

theorem PrefixOK.store {j : Nat} (h : PrefixOK m m' i j) (lim : j ≤ 60) (b : BitVec 8) :
    NameFrame m (memStore m' (nameAt i j) b) i ∧
    memLoad (memStore m' (nameAt i j) b) (nameAt i j) 8 = b ∧
    ∀ a < j, memLoad m (secondName + num a) 8 ≠ 0 ∧
      memLoad (memStore m' (nameAt i j) b) (nameAt i a) 8 = memLoad m (secondName + num a) 8 := by
  have := node_val i; have := i.isLt; have := nameVal i j lim
  refine ⟨⟨h.1.1.trans (sameArea.store (by omega) (by omega)),
    h.1.2.trans (sameArea.store (by omega) (by omega))⟩,
    memLoad_memStore _ _ (by decide) (by decide) _,?_⟩
  intro a ha; have := nameVal i a (by omega)
  rw [awayLoad (by omega) (by omega) (by omega)]; exact h.2 a ha

theorem nameWrite (s : Path r k l root sp P v) (room : Room (r.state k).cpu.external sp)
    (i : Slot) (j : Nat) (lim : j ≤ 60) :
    WritableBytes v (stride i + (num j <<< 0) + 0x222b08) 1 (locked (arena sp P)) := by
  rw [nameOffset]; have := nameVal i j lim; have := node_val i; have := i.isLt
  exact s.writeFS room _ _ (by omega) (by omega)

def Copied (r : KernelRun) (k : Nat) (root sp : Word) (P : Word → Prop) (m : Ram) (i : Slot)
    (v : View) := ∃ u w, Path r k u root sp P w ∧ w.pc = 0x204d0c ∧
  NameFrame m w.ram i ∧ nameCopy m w.ram secondName (label i) ∧
  w.g 4 = v.g 4 ∧ w.g 13 = v.g 13

theorem finishName {j : Nat} (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (s : Path r k l root sp P v) (pc : v.pc = 0x204d01) (ax : v.g 0 = num j)
    (r15 : v.g 15 = stride i) (lim : j ≤ 60) (h : PrefixOK m v.ram i j)
    (stop : j = 60 ∨ memLoad m (secondName + num j) 8 = 0) :
    Copied r k root sp P m i v := by
  have s := s.castReg 15 (stride i) r15
  have s := s.next o i204d01 pc trivial
  have s := s.castReg 0 (num j) (by
    change ((v.g 0).setWidth 32).setWidth 64 = _
    rw [ax]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,num_val _ (by omega)]; omega)
  have s := s.next o i204d03 rfl (nameWrite s room i j lim)
  have s := s.castRam (memStore v.ram (nameAt i j) (0#8))
    (congrArg (fun a => memStore v.ram a (0#8)) (nameOffset i j))
  obtain ⟨f,z,p⟩ := h.store lim 0
  exact ⟨_,_,s,rfl,f,⟨j,lim,stop,z,p⟩,rfl,rfl⟩

theorem renameCopy {j : Nat} (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (fuel : Nat) (eq : j+fuel = 60) (lt : j < 60)
    (s : Path r k l root sp P v) (pc : v.pc = 0x204ce0) (ax : v.g 0 = num j)
    (r15 : v.g 15 = stride i) (h : PrefixOK m v.ram i j) :
    Copied r k root sp P m i v := by
  induction fuel generalizing l j v with
  | zero => omega
  | succ n ih =>
    have lim := Nat.le_of_lt lt
    have s := s.castReg 15 (stride i) r15
    have s := s.castReg 0 (num j) ax
    have s := s.next o i204ce0 pc (by
      change Readable _ (num j + 0x629540) 1
      rw [BitVec.add_comm]
      have := srcVal j lim; exact s.readLow room (secondName + num j) 1 (by omega) (by omega))
    let b := memLoad m (secondName + num j) 8
    have s := s.castReg 1 ((b.setWidth 32).setWidth 64)
      (congrArg (fun x : BitVec 8 => (x.setWidth 32).setWidth 64) (h.read lim))
    have lo : ((b.setWidth 32).setWidth 64).setWidth 8 = b := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_setWidth]; omega
    have s := s.next o i204ce7 rfl trivial
    have s := s.next o i204ce9 rfl rfl
    have p := s.branch (if b = 0 then 0x204d01 else 0x204ceb) (by
      change (if (((b.setWidth 32).setWidth 64).setWidth 8 &&& ((b.setWidth 32).setWidth 64).setWidth 8 == 0) then 0x204d01 else 0x204ceb) = _
      simp only [lo,BitVec.and_self,beq_iff_eq])
    by_cases z : b = 0
    · have done := finishName o room s (p.trans (ite_eq_left z)) rfl rfl lim h (.inr z)
      exact done
    have s := s.next o i204ceb (p.trans (ite_eq_right z)) (nameWrite s room i j lim)
    let t := memStore v.ram (nameAt i j) b
    have s := s.castRam t (by
      change memStore v.ram (stride i + (num j <<< 0) + 0x222b08) (((b.setWidth 32).setWidth 64).setWidth 8) = _
      rw [lo,nameOffset])
    obtain ⟨fr,val,pr⟩ := h.store lim b
    have next : PrefixOK m t i (j+1) := by
      refine ⟨fr,?_⟩
      intro a ha
      by_cases e : a = j
      · subst a; exact ⟨z,val⟩
      exact pr a (by omega)
    have s := s.next o i204cf3 rfl trivial
    have s := s.castReg 0 (num (j+1)) (BitVec.ofNat_add _ _).symm
    have s := s.next o i204cf6 rfl trivial
    have s := s.next o i204cfa rfl rfl
    have p := s.branch (if j+1 = 60 then 0x204cfc else 0x204ce0) (by
      change (if !condHolds 4 (cmpSpec (num (j+1)) (60#64)) then 0x204ce0 else 0x204cfc) = _
      rw [condHolds_4,cmpSpec_ZF]
      by_cases e : j+1 = 60
      · rw [e]; decide
      have ne : num (j+1) ≠ 60#64 := by
        intro f; have h := congrArg BitVec.toNat f; rw [num_val _ (by omega)] at h; exact e h
      rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right e]; rfl)
    by_cases e : j+1 = 60
    · have s := s.next o i204cfc (p.trans (ite_eq_left e)) trivial
      have done := finishName o room s rfl (by rw [e]; rfl) rfl (by omega) next (.inl e)
      exact done
    have done := ih (j := j+1) (by omega) (by omega) s (p.trans (ite_eq_right e)) rfl rfl next
    exact done

end RamfsMut
end JobChannel.HTTPS.Agent.Low
