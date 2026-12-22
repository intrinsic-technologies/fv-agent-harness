import Harness.Proofs.RamfsChdir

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

def childAddr (j : Nat) := num (0x222afc + 8296*j)

theorem childOffset (i : Slot) :
    childAddr i.val + 0xffffffffffffffe4 = node i ∧
    childAddr i.val + 0 = node i + num 28 ∧
    childAddr i.val + 0xfffffffffffffffc = node i + num 24 := by
  have := i.isLt
  have e : (childAddr i.val).toNat = 0x222afc + 8296*i.val := num_val _ (by omega)
  refine ⟨?_,?_,?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,e,node_val]
    change (_ + 0xffffffffffffffe4) % 2^64 = _; omega
  · rw [plusZero]
    apply BitVec.eq_of_toNat_eq
    rw [e,field_val _ _ (by decide)]; omega
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,e,field_val _ _ (by decide)]
    change (_ + 0xfffffffffffffffc) % 2^64 = _; omega

theorem childStep (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (s : Path r k l root sp P v) (pc : v.pc = 0x2048b0)
    (ax : v.g 0 = childAddr i.val) (nz : 0 < i.val) :
    ∃ u w, Path r k u root sp P w ∧ w.ram = v.ram ∧ w.g = v.g ∧
      ((w.pc = 0x2048c1 ∧ child v.ram ((v.g 7).setWidth 32) i) ∨
       (w.pc = 0x204890 ∧ ¬child v.ram ((v.g 7).setWidth 32) i)) := by
  obtain ⟨a,b,c⟩ := childOffset i
  have s := s.castReg 0 (childAddr i.val) ax
  have gr : put v.g 0 (childAddr i.val) = v.g := by
    rw [←ax]; funext j; unfold put; split <;> simp_all only
  have s := s.next o i2048b0 pc (by
    change Readable _ (childAddr i.val + 0xffffffffffffffe4) 8
    rw [a]; simpa only [show num 0 = 0 by rfl,plusZero] using s.readNode room i 0 8 (by decide))
  have s := s.next o i2048b5 rfl rfl
  have p := s.branch (if ident v.ram i = 0 then 0x204890 else 0x2048b7) (by
    change (if condHolds 4 (cmpSpec (memLoad v.ram (childAddr i.val + 0xffffffffffffffe4) 64) 0) then 0x204890 else 0x2048b7) = _
    simp only [a,condHolds_4,cmpSpec_ZF,beq_iff_eq,ident]; rfl)
  by_cases id : ident v.ram i = 0
  · exact ⟨_,_,s,rfl,gr,.inr ⟨p.trans (ite_eq_left id),fun h => h.2.1 id⟩⟩
  have s := s.next o i2048b7 (p.trans (ite_eq_right id)) (by
    change Readable _ (childAddr i.val + 0) 4
    rw [b]; exact s.readNode room i 28 4 (by decide))
  have s := s.next o i2048ba rfl rfl
  have p := s.branch (if field v.ram i 28 = 0 then 0x204890 else 0x2048bc) (by
    change (if condHolds 4 (cmpSpec (memLoad v.ram (childAddr i.val + 0) 32) 0) then 0x204890 else 0x2048bc) = _
    simp only [b,condHolds_4,cmpSpec_ZF,beq_iff_eq,field]; rfl)
  by_cases links : field v.ram i 28 = 0
  · exact ⟨_,_,s,rfl,gr,.inr ⟨p.trans (ite_eq_left links),fun h => h.2.2.1 links⟩⟩
  have s := s.next o i2048bc (p.trans (ite_eq_right links)) (by
    change Readable _ (childAddr i.val + 0xfffffffffffffffc) 4
    rw [c]; exact s.readNode room i 24 4 (by decide))
  have s := s.next o i2048bf rfl rfl
  refine ⟨_,_,s,rfl,gr,?_⟩
  have p := s.branch (if field v.ram i 24 = (v.g 7).setWidth 32 then 0x2048c1 else 0x204890) (by
    change (if !condHolds 4 (cmpSpec (memLoad v.ram (childAddr i.val + 0xfffffffffffffffc) 32)
      ((v.g 7).setWidth 32)) then 0x204890 else 0x2048c1) = _
    rw [c,condHolds_4,cmpSpec_ZF]
    change (if !(field v.ram i 24 == (v.g 7).setWidth 32) then 0x204890 else 0x2048c1) = _
    by_cases e : field v.ram i 24 = (v.g 7).setWidth 32
    · rw [beq_iff_eq.mpr e,ite_eq_left e]; rfl
    rw [beq_eq_false_iff_ne.mpr e,ite_eq_right e]; rfl)
  by_cases e : field v.ram i 24 = (v.g 7).setWidth 32
  · exact .inl ⟨p.trans (ite_eq_left e),Nat.ne_of_gt nz,id,links,e⟩
  exact .inr ⟨p.trans (ite_eq_right e),fun h => e h.2.2.2⟩

def ChildResult (m : Ram) (d : U32) (x : Word) :=
  (x.setWidth 8 = 1 ∧ ∃ i, child m d i) ∨ (x.setWidth 8 = 0 ∧ ∀ i, ¬child m d i)

theorem childScan (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (fuel j : Nat) (eq : j + fuel = 256) (nz : 0 < j) (lt : j < 256)
    (s : Path r k l root sp P v) (pc : v.pc = 0x2048b0)
    (ax : v.g 0 = childAddr j) (si : v.g 6 = num j) (dl : (v.g 2).setWidth 8 = 1)
    (prev : ∀ i : Slot, i.val < j → ¬child v.ram ((v.g 7).setWidth 32) i) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x2048c1 ∧ w.ram = v.ram ∧
      ChildResult v.ram ((v.g 7).setWidth 32) (w.g 2) ∧
      w.g 1 = v.g 1 ∧ w.g 7 = v.g 7 ∧ w.g 4 = v.g 4 ∧
      w.g 12 = v.g 12 ∧ w.g 13 = v.g 13 ∧ w.g 14 = v.g 14 ∧ w.g 15 = v.g 15 := by
  induction fuel generalizing l v j with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,w,s,mem,g,h⟩ := childStep (i := ⟨j,lt⟩) o room s pc ax nz
    have reg (a : Gpr) : w.g a = v.g a := congrFun g a
    rcases h with ⟨p,hit⟩|⟨p,miss⟩
    · exact ⟨_,_,s,p,mem,.inl ⟨by rw [g,dl],_,hit⟩,reg _,reg _,reg _,reg _,reg _,reg _,reg _⟩
    have left (i : Slot) (le : i.val < j+1) : ¬child v.ram ((v.g 7).setWidth 32) i := by
      by_cases e : i.val = j
      · have ei : i = ⟨j,lt⟩ := Fin.ext e
        rw [ei]; exact miss
      exact prev i (by omega)
    have s := s.next o i204890 p trivial
    have s := s.next o i204897 rfl trivial
    have s := s.next o i20489b rfl rfl
    have s := s.next o i20489e rfl trivial
    have s := s.next o i2048a4 rfl trivial
    have s := s.next o i2048a7 rfl trivial
    have s := s.next o i2048ae rfl rfl
    have nx : w.g 6 + 1 = num (j+1) := by rw [g,si]; exact (BitVec.ofNat_add _ _).symm
    have below : condHolds 2 (cmpSpec (w.g 6) (255#64)) = decide (j < 255) := by
      rw [g,si,condHolds_2,Refine.cmpSpec_CF,num_val j (by omega)]; rfl
    have br := s.branch (if j+1 = 256 then 0x2048c1 else 0x2048b0) (by
      change (if condHolds 4 (cmpSpec (w.g 6 + 1) (256#64)) then 0x2048c1 else 0x2048b0) = _
      rw [nx,condHolds_4,cmpSpec_ZF]
      by_cases last : j+1 = 256
      · rw [last]; decide
      have ne : num (j+1) ≠ 256#64 := by
        intro e; have h := congrArg BitVec.toNat e
        rw [num_val _ (by omega)] at h; exact last h
      rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right last]; rfl)
    by_cases last : j+1 = 256
    · refine ⟨_,_,s,br.trans (ite_eq_left last),mem,.inr ⟨?_,fun i => left i (by have := i.isLt; omega)⟩,
        reg _,reg _,reg _,reg _,reg _,reg _,reg _⟩
      change (mergeGPR 8 (if condHolds 2 (cmpSpec (w.g 6) (255#64)) then 1#8 else 0#8) (w.g 2)).setWidth 8 = _
      rw [setWidth_mergeGPR8,below,decide_eq_false (by omega : ¬j < 255)]; rfl
    have next : w.g 0 + 0x2068 = childAddr (j+1) := by
      rw [g,ax]; unfold childAddr
      rw [show 0x222afc + 8296*(j+1) = 0x222afc+8296*j+8296 by omega]; exact (BitVec.ofNat_add _ _).symm
    obtain ⟨_,_,s,p,mm,result,b,c,d,e,f,g',h⟩ :=
      ih (j+1) (by omega) (by omega) (by omega) s (br.trans (ite_eq_right last)) next nx (by
        change (mergeGPR 8 (if condHolds 2 (cmpSpec (w.g 6) (255#64)) then 1#8 else 0#8) (w.g 2)).setWidth 8 = _
        rw [setWidth_mergeGPR8,below,decide_eq_true (by omega : j < 255)]; rfl) (by
        change ∀ i : Slot, i.val < j+1 → ¬child w.ram ((w.g 7).setWidth 32) i
        rw [mem,g]; exact left)
    refine ⟨_,_,s,p,mm.trans mem,?_,b.trans (reg _),c.trans (reg _),d.trans (reg _),e.trans (reg _),
      f.trans (reg _),g'.trans (reg _),h.trans (reg _)⟩
    rw [←mem,←g]; exact result

end RamfsMut
end JobChannel.HTTPS.Agent.Low
