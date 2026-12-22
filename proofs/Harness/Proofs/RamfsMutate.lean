import Harness.Proofs.RamfsMutOps
import Harness.Proofs.RamfsInit
import Harness.Proofs.RamfsOpen
import Harness.Proofs.RamfsRenameTail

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

def scaled (i : U32) : Word := BitVec.ofInt 64 ((i.setWidth 64).toInt * (0x2068#64).toInt)
def parentOf (m : Ram) (i : U32) := memLoad m (scaled i + 0x222af8) 32
def ParentBounds (m : Ram) := ∀ i : U32, i.toNat < 256 → (parentOf m i).toNat < 256

theorem scaled_val (i : U32) (bound : i.toNat < 256) : (scaled i).toNat = 8296*i.toNat := by
  have hx : (i.setWidth 64).toInt = (i.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (by omega),
      ite_eq_left (by omega)]
  have hy : (0x2068#64).toInt = 8296 := rfl
  have mul : (i.toNat : Int) * 8296 = ((8296 * i.toNat : Nat) : Int) := by omega
  unfold scaled
  rw [hx,hy,mul,BitVec.ofInt_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

def climb (m : Ram) (src : U32) : Nat → U32 → Bool
  | 0, i => i != 0
  | n+1, i => if i = 0 then false else
      let p := parentOf m i
      if p = src then true else climb m src n p

def isAncestor (m : Ram) (src dest : U32) :=
  if dest = src then true else climb m src 255 dest

def ancestorExit (found : Bool) : Word := if found then 0x204bfb else 0x204c2e

def walkEnd (r : KernelRun) (k : Nat) (root : Word) (found : Bool) : Prop :=
  ∃ l, Reached r l root (ancestorExit found) ∧ Flow r k l (fun _ => False) ∧
    ∀ j, j ≠ 0 → j ≠ 6 → reg (stage r l) j = reg (stage r k) j

private def walkRegs (r : KernelRun) (k : Nat) (v : View) :=
  ∀ j, j ≠ 0 → j ≠ 6 → v.g j = reg (stage r k) j

private theorem finishWalk {found : Bool} (s : Segment r k l root (fun _ => False) v)
    (saved : walkRegs r k v) (pc : v.pc = ancestorExit found) : walkEnd r k root found :=
  ⟨l,s.dest pc,s.flow,fun j x y => (s.model.regs j).trans (saved j x y)⟩

private theorem walkLoop (o : Ordinary r) (live : Tables (r.state k).cpu.external)
    (bounds : ParentBounds (r.state k).cpu.external)
    (fuel : Nat) (s : Segment r k l root (fun _ => False) v) (pc : v.pc = 0x204c0c)
    (saved : walkRegs r k v) (m : v.ram = (r.state k).cpu.external)
    (budget : ((v.g 0).setWidth 32).toNat + fuel = 255)
    (inside : ((v.g 6).setWidth 32).toNat < 256) :
    walkEnd r k root (climb (r.state k).cpu.external (lo (stage r k) 1) fuel ((v.g 6).setWidth 32)) := by
  induction fuel generalizing v l with
  | zero =>
    have a := s.next o i204c0c pc trivial
    have b := a.next o i204c0e rfl rfl
    by_cases stop : (v.g 6).setWidth 32 = 0
    · apply finishWalk b saved
      change (if ((v.g 6).setWidth 32 &&& (v.g 6).setWidth 32 == 0) then 0x204c2e else 0x204c10) = _
      rw [stop]; rfl
    have c := b.next o i204c10 (by
      change (if ((v.g 6).setWidth 32 &&& (v.g 6).setWidth 32 == 0) then 0x204c2e else 0x204c10) = (0x204c10 : Word)
      rw [BitVec.and_self,beq_eq_false_iff_ne.mpr stop]; rfl) trivial
    have d := c.next o i204c15 rfl rfl
    apply finishWalk d saved
    change (if condHolds 7 (cmpSpec ((v.g 0).setWidth 32) 254) then 0x204bfb else 0x204c17) = _
    rw [cmpSpec_ja,decide_eq_true (by change 254 < _; omega)]
    simp [climb,ancestorExit]; exact stop
  | succ n ih =>
    have a := s.next o i204c0c pc trivial
    have b := a.next o i204c0e rfl rfl
    rw [climb]
    by_cases stop : (v.g 6).setWidth 32 = 0
    · rw [ite_eq_left stop]
      apply finishWalk b saved
      change (if ((v.g 6).setWidth 32 &&& (v.g 6).setWidth 32 == 0) then 0x204c2e else 0x204c10) = _
      rw [stop]; rfl
    rw [ite_eq_right stop]
    have c := b.next o i204c10 (by
      change (if ((v.g 6).setWidth 32 &&& (v.g 6).setWidth 32 == 0) then 0x204c2e else 0x204c10) = (0x204c10 : Word)
      rw [BitVec.and_self,beq_eq_false_iff_ne.mpr stop]; rfl) trivial
    have d := c.next o i204c15 rfl rfl
    have e := d.next o i204c17 (by
      change (if condHolds 7 (cmpSpec ((v.g 0).setWidth 32) 254) then 0x204bfb else 0x204c17) = (0x204c17 : Word)
      rw [cmpSpec_ja,decide_eq_false (by change ¬254 < _; omega)]; rfl) trivial
    have f := e.next o i204c19 rfl trivial
    let idx := (v.g 6).setWidth 32
    let par := parentOf v.ram idx
    have g := f.next o i204c20 rfl (by
      change Readable _ (scaled idx + 0x222af8) 4
      have sv := scaled_val idx inside
      have ad : (scaled idx + 0x222af8).toNat = (scaled idx).toNat + 0x222af8 :=
        Pipes.small_add (a := scaled idx) (i := 0x222af8) (by unfold idx at *; omega)
      exact areaRead (f.area live (by omega) (by unfold idx at *; omega)) rfl)
    have h := g.next o i204c26 rfl trivial
    have i := h.next o i204c28 rfl trivial
    have j := i.next o i204c2a rfl rfl
    let regs := put (put (put (put v.g 6 (idx.setWidth 64)) 6 (scaled idx)) 6 (par.setWidth 64))
      0 (((v.g 0).setWidth 32 + 1).setWidth 64)
    have save (a : Gpr) (x : a ≠ 0) (y : a ≠ 6) : regs a = reg (stage r k) a := by
      simp only [regs,put,ite_eq_right x,ite_eq_right y]
      exact saved a x y
    have src : (v.g 1).setWidth 32 = lo (stage r k) 1 := congrArg (BitVec.setWidth 32)
      (saved 1 (by decide) (by decide))
    have pe : (par.setWidth 64).setWidth 32 = parentOf (r.state k).cpu.external idx := by
      rw [lo_of_setWidth64]; unfold par; rw [m]
    dsimp only
    by_cases hit : parentOf (r.state k).cpu.external idx = lo (stage r k) 1
    · rw [ite_eq_left hit]
      have fin := j.next o i204c2c (by
        change (if !(condHolds 4 (cmpSpec ((par.setWidth 64).setWidth 32) ((v.g 1).setWidth 32))) then
          0x204c0c else 0x204c2c) = (0x204c2c : Word)
        rw [pe,hit,src,condHolds_4,cmpSpec_ZF,beq_self_eq_true]; rfl) trivial
      exact finishWalk fin save rfl
    · rw [ite_eq_right hit,←pe]
      refine ih j ?_ save m ?_ ?_
      · change (if !(condHolds 4 (cmpSpec ((par.setWidth 64).setWidth 32) ((v.g 1).setWidth 32))) then
          0x204c0c else 0x204c2c) = (0x204c0c : Word)
        rw [pe,src,condHolds_4,cmpSpec_ZF,beq_eq_false_iff_ne.mpr hit]; rfl
      · change ((((v.g 0).setWidth 32 + 1).setWidth 64).setWidth 32).toNat + n = 255
        rw [lo_of_setWidth64,BitVec.toNat_add]
        change (((v.g 0).setWidth 32).toNat + 1) % 2^32 + n = 255
        omega
      · change ((par.setWidth 64).setWidth 32).toNat < 256
        rw [pe]; exact bounds idx inside

theorem is_ancestor (o : Ordinary r) (h : Reached r k root 0x204bf6)
    (map : Direct.Mapped r k root) (live : Tables (r.state k).cpu.external)
    (bounds : ParentBounds (r.state k).cpu.external) (inside : (lo (stage r k) 14).toNat < 256) :
    walkEnd r k root (isAncestor (r.state k).cpu.external (lo (stage r k) 1) (lo (stage r k) 14)) := by
  have a := (beginSegment (fun _ => False) h map).next o i204bf6 rfl trivial
  have b := a.next o i204bf9 rfl rfl
  unfold isAncestor
  by_cases hit : lo (stage r k) 14 = lo (stage r k) 1
  · rw [ite_eq_left hit]
    apply finishWalk b (fun _ _ _ => rfl)
    change (if !(condHolds 4 (cmpSpec (lo (stage r k) 14) (lo (stage r k) 1))) then
      0x204c07 else 0x204bfb) = _
    rw [hit,condHolds_4,cmpSpec_ZF,beq_self_eq_true]; rfl
  · rw [ite_eq_right hit]
    have c := b.next o i204c07 (by
      change (if !(condHolds 4 (cmpSpec (lo (stage r k) 14) (lo (stage r k) 1))) then
        0x204c07 else 0x204bfb) = (0x204c07 : Word)
      rw [condHolds_4,cmpSpec_ZF,beq_eq_false_iff_ne.mpr hit]; rfl) trivial
    have d := c.next o i204c09 rfl trivial
    have out := walkLoop o live bounds 255 d rfl (by
      intro j x y
      change put (put (reg (stage r k)) 0 _) 6 _ j = _
      simp only [put,ite_eq_right x,ite_eq_right y]) rfl (by
        change ((((lo (stage r k) 0 ^^^ lo (stage r k) 0).setWidth 64).setWidth 32).toNat + 255) = 255
        rw [BitVec.xor_self]; rfl) (by
        change (((lo (stage r k) 14).setWidth 64).setWidth 32).toNat < 256
        rw [lo_of_setWidth64]; exact inside)
    change walkEnd r k root (climb _ _ _ (((lo (stage r k) 14).setWidth 64).setWidth 32)) at out
    rw [lo_of_setWidth64] at out
    exact out

variable {slot : Fin 16} {m m' : Ram} {i : Slot}

theorem renameInvalid (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204bfb)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  have s := s.next o i204bfb pc trivial
  have s := s.next o i204c02 rfl trivial
  exact renameReject o room low s rfl ptr saved r13 einval rfl (by decide)

theorem renameWalk (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204bf6)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root) (children : ChildrenABI r root)
    (parents : ParentBounds (r.state k).cpu.external)
    (i par : Slot) (srcPair : ResolvedPair r k root sp i par)
    (r14 : v.g 14 = num par.val) (r15 : v.g 15 = stride i)
    (x : U32) (bx : v.g 3 = x.setWidth 64) (ne : ix i ≠ x)
    (valid : x = 0xffffffff ∨ x.toNat < 256) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  have bound : ParentBounds (r.state l).cpu.external := by
    intro a ha
    have := scaled_val a ha
    have addr : (scaled a + 0x222af8).toNat = (scaled a).toNat+0x222af8 :=
      Pipes.small_add (a := scaled a) (i := 0x222af8) (by omega)
    unfold parentOf
    rw [s.load (by omega),sameArea.load same _ _ (by omega) (by omega) (by decide)]
    exact parents a ha
  have inside : (lo (stage r l) 14).toNat < 256 := by
    rw [lo,s.model.regs,r14,idx32,ix_val]; exact par.isLt
  obtain ⟨u,dest,fl,regs⟩ := is_ancestor o (s.dest pc) s.map (s.tables room) bound inside
  have stay (j : Gpr) (a : j ≠ 0) (b : j ≠ 6) : reg (stage r u) j = v.g j :=
    (regs j a b).trans (s.model.regs _)
  unfold frameRename at saved
  have fr := s.spills fl room saved (by simp) (by intro _ _ _ e; contradiction)
  have st := (stay 4 (by decide) (by decide)).trans ptr
  have r13' := (stay 13 (by decide) (by decide)).trans r13
  have intact : Agrees (r.state k).cpu.external (r.state u).cpu.external :=
    sameArea.trans same (s.sameArea fl (by decide) (by intro _ _ _ e; contradiction))
  have t := s.rebase dest fl (by intro _ e; contradiction) (by intro _ e; contradiction)
  cases found : isAncestor (r.state l).cpu.external (lo (stage r l) 1) (lo (stage r l) 14) with
  | false =>
    rw [found] at t
    exact renameTarget o room low t rfl st fr r13' intact put children i par srcPair
      ((stay 14 (by decide) (by decide)).trans r14) ((stay 15 (by decide) (by decide)).trans r15) x
      ((stay 3 (by decide) (by decide)).trans bx) ne valid
  | true =>
    rw [found] at t
    exact renameInvalid o room low t rfl st fr r13'

theorem renameBoth (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204b23)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root) (children : ChildrenABI r root)
    (parents : ParentBounds (r.state k).cpu.external)
    (bx : v.g 3 = Roles.procAddr slot) (bp : v.g 5 = down sp 8)
    (par1 : (memLoad v.ram (down sp 56) 32).toNat < 256)
    (src : memLoad v.ram (down sp 52) 32 = 0xffffffff ∨ (memLoad v.ram (down sp 52) 32).toNat < 256)
    (par2 : (memLoad v.ram (down sp 48) 32).toNat < 256)
    (dst : memLoad v.ram (down sp 44) 32 = 0xffffffff ∨ (memLoad v.ram (down sp 44) 32).toNat < 256) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by

  have s := s.castReg 5 (down sp 8) bp
  have s := s.castReg 3 (Roles.procAddr slot) bx
  have resolved (i par : Slot) (srcIx : memLoad v.ram (down sp 52) 32 = ix i)
      (parIx : memLoad v.ram (down sp 48) 32 = ix par) : ResolvedPair r k root sp i par := by
    have a := room.cell 52 (by decide); have b := room.cell 48 (by decide)
    exact ⟨l,s.flow.order,s.dest pc,(s.load (by have := a.hi; omega)).trans srcIx,
        (s.load (by have := b.hi; omega)).trans parIx⟩
  let y := memLoad v.ram (down sp 52) 32
  let x := memLoad v.ram (down sp 44) 32
  have s := s.next o i204b23 pc (by change Readable _ (down sp 8 + (-num 44)) 4; rw [localDisp]; exact (s.room room).read 52 4 (by decide) (by decide))
  have s := s.castReg 1 (y.setWidth 64) (by change (memLoad v.ram (down sp 8 + (-num 44)) 32).setWidth 64 = _; rw [localDisp])
  have s := s.next o i204b26 rfl trivial
  have s := s.next o i204b2b rfl trivial
  have s := s.next o i204b32 rfl trivial
  have s := s.next o i204b35 rfl rfl

  have choice := indexPC y 0x204b0e 0x204b37
  by_cases miss : y = 0xffffffff
  · exact renameReject o room low s (choice.trans (ite_eq_left miss)) ptr saved r13 enoent rfl (by decide)
  obtain ⟨i,srcIx⟩ := asSlot (src.resolve_left miss)
  obtain ⟨orig,origIx⟩ := asSlot par1
  obtain ⟨par,parIx⟩ := asSlot par2
  have srcPair := resolved i par srcIx parIx
  have s := s.castReg 1 (num i.val) ((congrArg (BitVec.setWidth 64) srcIx).trans (ix_ext i))
  have s := s.next o i204b37 (choice.trans (ite_eq_right miss)) trivial
  obtain ⟨s,h⟩ := s.fork o i204b3a rfl rfl 0x204bfb 0x204b40 false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameInvalid o room low s pc ptr saved r13
  have s := s.next o i204b40 pc (s.readLow room 0x629400 1 (by decide) (by decide))
  obtain ⟨s,h⟩ := s.fork o i204b47 rfl rfl 0x204bfb 0x204b4d false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameInvalid o room low s pc ptr saved r13
  have s := s.next o i204b4d pc (s.readLow room 0x629540 1 (by decide) (by decide))
  obtain ⟨s,h⟩ := s.fork o i204b54 rfl rfl 0x204bfb 0x204b5a false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameInvalid o room low s pc ptr saved r13
  have s := s.next o i204b5a pc (by change Readable _ (down sp 8 + (-num 48)) 4; rw [localDisp]; exact (s.room room).read 56 4 (by decide) (by decide))
  have s := s.castReg 0 (num orig.val) (by change (memLoad v.ram (down sp 8 + (-num 48)) 32).setWidth 64 = _; rw [localDisp,origIx,ix_ext])
  have s := s.next o i204b5d rfl (s.proc room slot 700 (by decide))
  have s := s.next o i204b63 rfl trivial
  have s := s.castReg 0 (stride orig) rfl
  have s := s.next o i204b6a rfl (readAt s room orig 16 4 (by decide))
  have s := s.next o i204b70 rfl trivial
  have s := s.next o i204b72 rfl trivial
  have s := s.next o i204b75 rfl (readAt s room orig 20 4 (by decide))
  have s := s.next o i204b7b rfl rfl
  have s := s.next o i204b7e rfl trivial
  have s := s.next o i204b80 rfl trivial
  have s := s.next o i204b87 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204b8b rfl rfl 0x204b0e 0x204b8d true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameReject o room low s pc ptr saved r13 eacces rfl (by decide)
  have s := s.next o i204b8d pc (by change Readable _ (down sp 8 + (-num 40)) 4; rw [localDisp]; exact (s.room room).read 48 4 (by decide) (by decide))
  have s := s.castReg 14 (num par.val) (by change (memLoad v.ram (down sp 8 + (-num 40)) 32).setWidth 64 = _; rw [localDisp,parIx,ix_ext])
  have s := s.next o i204b91 rfl trivial
  have s := s.castReg 6 (stride par) rfl
  have s := s.next o i204b98 rfl (readAt s room par 16 4 (by decide))
  have s := s.next o i204b9e rfl trivial
  have s := s.next o i204ba1 rfl trivial
  have s := s.next o i204ba5 rfl (readAt s room par 20 4 (by decide))
  have s := s.next o i204bab rfl rfl
  have s := s.next o i204baf rfl trivial
  have s := s.next o i204bb2 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204bb6 rfl rfl 0x204b0e 0x204bbc true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameReject o room low s pc ptr saved r13 eacces rfl (by decide)
  have s := s.next o i204bbc pc (readAt s room par 28 4 (by decide))
  have s := s.next o i204bc3 rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204bca rfl rfl 0x204b0e 0x204bd0 false (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameReject o room low s pc ptr saved r13 enoent rfl (by decide)
  have s := s.next o i204bd0 pc (by change Readable _ (down sp 8 + (-num 36)) 4; rw [localDisp]; exact (s.room room).read 44 4 (by decide) (by decide))
  have s := s.castReg 3 (x.setWidth 64) (by change (memLoad v.ram (down sp 8 + (-num 36)) 32).setWidth 64 = _; rw [localDisp])
  have s := s.next o i204bd3 rfl trivial
  have s := s.next o i204bd5 rfl rfl

  have p := s.branch (if ix i = x then 0x204d0c else 0x204bdb) (by
    change (if condHolds 4 (cmpSpec ((num i.val).setWidth 32) ((x.setWidth 64).setWidth 32)) then 0x204d0c else 0x204bdb) = _
    simp only [idx32,lo_of_setWidth64,condHolds_4,cmpSpec_ZF,beq_iff_eq])
  by_cases noop : ix i = x
  · apply renameCommit o room low s (p.trans (ite_eq_left noop)) ptr saved r13
    intro m eq
    have f : Agrees (r.state k).cpu.external m := sameArea.trans same eq
    exact ⟨i,par,srcPair,(f.entire i).payload,.inl f⟩
  have s := s.next o i204bdb (p.trans (ite_eq_right noop)) trivial
  have s := s.castReg 15 (stride i) rfl
  have s := s.next o i204be2 rfl trivial
  have s := s.next o i204be7 rfl (readAt s room i 16 4 (by decide))
  have s := s.next o i204bee rfl trivial
  obtain ⟨s,h⟩ := s.fork o i204bf4 rfl rfl 0x204c2e 0x204bf6 true (fun _ => rfl)
  rcases h with ⟨pc,_⟩|⟨pc,_⟩
  · exact renameTarget o room low s pc ptr saved r13 same put children i par srcPair rfl rfl x rfl noop dst
  · exact renameWalk o room low s pc ptr saved r13 same put children parents i par srcPair rfl rfl x rfl noop dst

theorem renameSecond (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (low : ret.toNat < 2^32)
    (s : Mutating r k l root sp slot false v) (pc : v.pc = 0x204ae6)
    (ptr : v.g 4 = down sp 56) (saved : frameRename r k sp ret v.ram)
    (r13 : v.g 13 = reg (stage r k) 13)
    (same : Agrees (r.state k).cpu.external v.ram) (put : PutABI r root) (children : ChildrenABI r root)
    (parents : ParentBounds (r.state k).cpu.external)
    (cb : ResolveABI r root) (bx : v.g 3 = Roles.procAddr slot) (_r14 : v.g 14 = reg (stage r k) 2)
    (bp : v.g 5 = down sp 8) (raw : RawResult v.ram sp 56 52 0x629400 (v.g 0)) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  have a := s.next o i204ae6 pc trivial
  have b := a.next o i204ae9 rfl rfl
  have p := nonzeroPC (v.g 0) 0x204b0e 0x204aeb
  by_cases ok : v.g 0 = 0
  case neg =>
    exact renameReject o room low b (p.trans (ite_eq_right ok)) ptr saved r13 _ rfl (raw.1.resolve_left ok)
  obtain ⟨par,src,_⟩ := raw.2 ok
  have s := b.castReg 5 (down sp 8) bp
  have s := s.next o i204aeb (p.trans (ite_eq_left ok)) trivial
  have s := s.next o i204aef rfl trivial
  have s := s.next o i204af3 rfl trivial
  have s := s.next o i204af8 rfl trivial
  have s := s.next o i204afe rfl trivial
  have s := s.next o i204b01 rfl trivial
  unfold frameRename at saved
  have fr := saved.localStore (s.room room) (d := 64) (b := 0x204b09#64) (by decide) (by simp)
  have s := s.pushSlot room i204b04 o rfl 0x204b09 0x203f10 56 (by decide) ptr id rfl
  have call := s.caller room 0x203f10 0x204b09 64 (by decide) (by decide) rfl rfl
    (memLoad_memStore _ _ (by decide) (by decide) _)
  obtain ⟨u,t,st,keep,frame',same',res,first,_⟩ := resolveCall cb room s slot 64 48 44
    0x629440 0x629540 0x204b09 (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    (by decide) (by decide) (by decide) (by decide) call fr bx rfl
    (localDisp sp 40) (localDisp sp 36) rfl
  have eq : Agrees (r.state k).cpu.external (r.state u).cpu.external :=
    sameArea.trans (sameArea.trans same
      (restrictArea (stackSame (b := 0x204b09#64) room 64 (by decide) (by decide)) _ _ (by decide) (by decide))) same'
  have firstPair (i : Nat) (le : 52 ≤ i) (hi : i ≤ 56) :
      memLoad (r.state u).cpu.external (down sp i) 32 = memLoad v.ram (down sp i) 32 := by
    rw [first i 32 (by omega) (by omega) (by omega) (by omega)]
    exact stackAway (d := 64) room (by omega) (by decide) (by decide) (by omega) (by omega)
  have ptr' := st.trans (down_add sp 56 8)
  have r13' := (keep 13 (by decide)).trans r13
  have t := t.next o i204b09 rfl trivial
  have t := t.next o i204b0c rfl rfl
  have p := zeroPC (reg (stage r u) 0) 0x204b23 0x204b0e
  by_cases good : reg (stage r u) 0 = 0
  case neg =>
    exact renameReject o room low t (p.trans (ite_eq_right good)) ptr' frame' r13' _ rfl (res.1.resolve_left good)
  obtain ⟨parent,dst,_⟩ := res.2 good
  have src' := firstPair 52 (by decide) (by decide)
  have par' := firstPair 56 (by decide) (by decide)
  rw [←src'] at src
  rw [←par'] at par
  exact renameBoth o room low t (p.trans (ite_eq_left good)) ptr' frame' r13' eq put children parents
    ((keep 3 (by decide)).trans bx) (keep 5 (by decide)) par src parent dst

theorem sys_rename (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x204ab0 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot)
    (cb : ResolveABI r root) (put : PutABI r root) (children : ChildrenABI r root)
    (parents : ParentBounds (r.state k).cpu.external) :
    Mutation r k root ret sp slot false (Renamed r k root sp) := by
  by_cases no : Deny r k
  · exact mutDenied (sys_rename_denied o entry.reach entry.ptr
      ⟨by rw [←down_zero sp]; exact room.cell 0 (by decide),entry.val⟩ entry.low (capabilityRead room di) no)
  obtain ⟨_,s,ptr,saved,eq,raw,r13,bx,r14,bp⟩ :=
    renameResolve o room entry map slot di no cb (cwdPart slot false)
  exact renameSecond o room entry.low s rfl ptr saved r13 eq put children parents cb bx r14 bp raw

theorem sysRename_preserves_confinedFds (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (entry : Entry r k root 0x204ab0 sp ret) (map : Direct.Mapped r k root)
    (slot : Fin 16) (di : reg (stage r k) 7 = Roles.procAddr slot)
    (cb : ResolveABI r root) (put : PutABI r root) (children : ChildrenABI r root)
    (parents : ParentBounds (r.state k).cpu.external) :
    ∃ u, SyscallResult r k u root ret sp (reg (stage r u) 0) (MutMask sp slot false) ∧ Preserved r k u :=
  (sys_rename o room entry map slot di cb put children parents).preserves_confinedFds

end RamfsMut
end JobChannel.HTTPS.Agent.Low
