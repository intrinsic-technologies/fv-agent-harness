import Harness.Proofs.RamfsBoot
import Harness.Proofs.RamfsCalls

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

namespace BootFS
variable {m m' : Ram} {i : Slot} {j : Nat}

def zeroPrefix (m : Ram) (i : Slot) (j : Nat) :=
  ∀ a : Word, (node i).toNat ≤ a.toNat → a.toNat < (node i).toNat+j → memLoad m a 8 = 0

theorem zeroPrefix.store (h : zeroPrefix m i j) (lim : j < 8296) :
    zeroPrefix (memStore m (node i + num j) (0#8)) i (j+1) := by
  have := i.isLt; have := node_val i; have := field_val i j (by omega)
  intro a lo hi
  by_cases eq : a.toNat = (node i + num j).toNat
  · rw [BitVec.eq_of_toNat_eq eq]; exact memLoad_memStore _ _ (by decide) (by decide) _
  rw [awayLoad (by omega) (by omega) (by omega)]
  exact h a lo (by omega)

theorem zeroPrefix.read (h : zeroPrefix m i 8296) (a : Word) (n : Nat) (width : n = 32 ∨ n = 64)
    (lo : (node i).toNat ≤ a.toNat) (hi : a.toNat + n/8 ≤ (node i).toNat + 8296) :
    memLoad m a n = 0 := by
  have := node_val i; have := i.isLt
  apply memLoad_eq_of_memByte (by rcases width with rfl|rfl <;> decide)
  intro j hj
  have := Pipes.small_add (a := a) (i := j) (by omega)
  have z := h (a + BitVec.ofNat 64 j) (by omega) (by omega)
  have b := storedByte_memLoad m (a + BitVec.ofNat 64 j) (n := 8) 0 (by decide)
  rw [z,show a + BitVec.ofNat 64 j + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 j by simp] at b
  rw [←b]; simp [storedByte,Nat.shiftRight_eq_div_pow]

abbrev Clearing (r : KernelRun) (k l : Nat) (root sp : Word) (i : Slot) :=
  Segment r k l root (callMask sp (RangeMask (node i) 8296))

theorem memsetLoop (o : Ordinary r) (live : Tables (r.state k).cpu.external)
    (fuel : Nat) (eq : j+fuel = 8296) (lt : j < 8296)
    (s : Clearing r k l root sp i v) (pc : v.pc = 0x206f00)
    (di : v.g 0 = node i) (si : v.g 6 = 0) (dx : v.g 2 = 8296) (cx : v.g 1 = num j)
    (h : zeroPrefix v.ram i j) :
    ∃ u w, Clearing r k u root sp i w ∧ w.pc = 0x206f0c ∧ w.g 0 = node i ∧
      zeroPrefix w.ram i 8296 ∧ sameArea v.ram w.ram 0x1200000 0x1600000 ∧
      w.g 4 = v.g 4 ∧ w.g 3 = v.g 3 ∧ w.g 12 = v.g 12 ∧ w.g 13 = v.g 13 ∧
      w.g 14 = v.g 14 ∧ w.g 15 = v.g 15 := by
  induction fuel generalizing v l j with
  | zero => omega
  | succ n ih =>
    have ad := field_val i j (by omega); have := i.isLt; have := node_val i
    have s := s.castReg 0 (node i) di
    have s := s.castReg 1 (num j) cx
    have s := s.castReg 6 0 si
    have s := s.castReg 2 8296 dx
    have off : node i + (num j <<< 0) + 0 = node i + num j := by
      rw [BitVec.shiftLeft_zero]; exact BitVec.add_zero _
    have s := s.next o i206f00 pc (by
      change WritableBytes _ (node i + (num j <<< 0) + 0) 1 _
      rw [off]; apply areaWrite (s.area live (by omega) (by omega)) rfl
      intro a ha; have := Pipes.small_add (a := node i + num j) (i := a) (by omega)
      exact .inr ⟨by omega,by omega⟩)
    let t := memStore v.ram (node i + num j) (0#8)
    have s := s.castRam t (congrArg (fun x => memStore v.ram x (0#8)) off)
    have fr : sameArea v.ram t 0x1200000 0x1600000 := sameArea.store (by omega) (by omega)
    have next := h.store lt
    have s := s.next o i206f04 rfl trivial
    have s := s.castReg 1 (num (j+1)) (BitVec.ofNat_add _ _).symm
    have s := s.next o i206f07 rfl trivial
    have s := s.next o i206f0a rfl rfl
    have br := s.branch (if j+1 = 8296 then 0x206f0c else 0x206f00) (by
      change (if !condHolds 4 (cmpSpec (8296#64) (num (j+1))) then 0x206f00 else 0x206f0c) = _
      rw [condHolds_4,cmpSpec_ZF]
      by_cases e : j+1 = 8296
      · rw [e]; decide
      have ne : 8296#64 ≠ num (j+1) := by
        intro a; have b := congrArg BitVec.toNat a.symm; rw [num_val _ (by omega)] at b; exact e b
      rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right e]; rfl)
    by_cases last : j+1 = 8296
    · rw [last] at next
      exact ⟨_,_,s,br.trans (ite_eq_left last),rfl,next,fr,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨_,_,s,p,a,z,keep,b,c,d,e,f,g⟩ := ih (j := j+1) (by omega) (by omega)
      s (br.trans (ite_eq_right last)) rfl rfl rfl rfl next
    exact ⟨_,_,s,p,a,z,fr.trans keep,b,c,d,e,f,g⟩

theorem memsetInode (o : Ordinary r) : ClearABI r root := by
  intro k ret sp i entry ptr top low arg fill len map live cell
  let mask := callMask sp (RangeMask (node i) 8296)
  have s := (beginSegment mask entry map).castReg 4 sp ptr
  have s := s.next o i206ef0 rfl (by
    refine ⟨cell,?_⟩
    intro j hj
    have := cell.lo; have := cell.hi; have := sub8Bound cell
    have := Pipes.small_add (a := sp - 8) (i := j) (by omega)
    change locked mask (sp-8 + BitVec.ofNat 64 j)
    refine ⟨.inl ⟨by omega,by omega⟩,?_⟩
    intro tab; have : 0x1a00000 ≤ _ := tab.1; omega)
  have s := s.next o i206ef1 rfl trivial
  have s := s.next o i206ef4 rfl trivial
  have s := s.next o i206ef7 rfl trivial
  have s := s.next o i206efa rfl rfl
  have s := s.next o i206efc ((zeroPC _ 0x206f0c 0x206efc).trans
    (ite_eq_right (by rw [len]; decide : reg (stage r k) 2 ≠ 0))) trivial
  have s := s.next o i206efe rfl trivial
  obtain ⟨u,w,s,pc,ax,z,frame,st,bx,r12,r13,r14,r15⟩ := memsetLoop (sp := sp) (i := i) (j := 0) o live
    8296 rfl (by decide) s rfl arg fill len (xorLow (reg (stage r k) 1)) (by intro a lo hi; omega)
  let m := memStore (r.state k).cpu.external (sp-8) (reg (stage r k) 5)
  change sameArea m w.ram 0x1200000 0x1600000 at frame
  have bp : memLoad w.ram (sp-8) 64 = reg (stage r k) 5 := by
    rw [frame.load _ 64 cell.lo cell.hi (by decide)]
    exact memLoad_memStore _ _ (by decide) (by decide) _
  have rt : memLoad w.ram sp 64 = ret := by
    rw [frame.load _ 64 top.lo top.hi (by decide)]
    unfold m; rw [awayLoad top.hi cell.hi (.inr (sub8Bound cell))]; exact top.value
  have s := s.castReg 4 (sp-8) st
  have s := s.next o i206f0c pc (s.cell cell)
  have s := s.castReg 4 sp (BitVec.sub_add_cancel _ _)
  have s := s.castReg 5 (reg (stage r k) 5) bp
  have s := s.next o i206f0d rfl ⟨s.cell top.toCell,by change (memLoad w.ram sp 64).toNat < _; rw [rt]; exact low⟩
  refine ⟨_,⟨s.dest rt,s.model.regs 4,(s.model.regs 0).trans ax,?_,s.flow⟩,?_⟩
  · intro j cal ne
    rw [s.model.regs]
    rw [callee_saved_mem] at cal
    rcases cal with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | contradiction | rfl | exact bx | exact r12 | exact r13 | exact r14 | exact r15
  · intro a n width lo hi
    have := node_val i; have := i.isLt
    rw [s.load (by omega)]
    exact z.read a n width lo hi

end BootFS

end RamfsMut
end JobChannel.HTTPS.Agent.Low
