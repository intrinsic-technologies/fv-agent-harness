import Harness.Proofs.StackSourceCopy
import X86Proofs.Instructions.Add.Generated.MR.Triple
import X86Proofs.Instructions.Or.Generated.RR.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Add.Generated.RR.Triple
import X86Proofs.Instructions.Test.Generated.R8.Triple
import Harness.Proofs.RamfsReadWrite
import Harness.Proofs.RuntimeBytes
import Harness.Proofs.CopyBridge

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop Channel
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)

namespace Ramfs.Pinned

def sys_lseek : List UInt8 := RuntimeBytes.sys_lseek

def sys_fstat : List UInt8 := RuntimeBytes.sys_fstat

end Ramfs.Pinned

namespace Ramfs

variable {r : KernelRun} {k l t n depth : Nat} {root ret a p sp : Word}
  {slot : Fin 16} {fd : Fin 32} {idx : Fin 128} {wr : Bool}
  {m m' : Ram} {buf asked : Word}

private theorem staticLoad (s : Pipes.Static m' m) (a : Word) (n : Nat)
    (bd : a.toNat+n/8 ≤ 0x1200000) : memLoad m' a n = memLoad m a n :=
  memLoad_eq_of_bytes _ _ _ _ fun j hj =>
    s _ (by rw [Pipes.small_add (by omega)]; omega)

private theorem staticLive (s : Pipes.Static m' m) (live : LiveTables m) : LiveTables m' := by
  intro x lo hi
  rw [s _ (by omega)]
  exact live x lo hi

structure FileEntry (r : KernelRun) (k : Nat) (root ret : Word) (wr : Bool) (depth : Nat)
    (slot : Fin 16) (fd : Fin 32) (idx : Fin 128) (buf asked : Word) : Prop
    extends Entering r k root (sysPC wr) ret (depth+pushes wr) where
  tables : LiveTables (r.state k).cpu.external
  handle : fdOfile (r.state k).cpu.external slot fd = idx.val + 1
  file : ofileKind (r.state k).cpu.external idx = 1
  proc : reg (stage r k) 7 = Roles.procAddr slot
  arg : reg (stage r k) 6 = num fd.val
  address : reg (stage r k) 2 = buf
  count : reg (stage r k) 1 = asked

structure FilePath (r : KernelRun) (k l : Nat) (root ret pc : Word) (wr : Bool) (depth : Nat)
    (slot : Fin 16) (idx : Fin 128) (buf asked : Word) : Prop where
  dest : Reached r l root pc
  over : Pipes.Over r k l
  high : Held r k l
  stack : Returning r k l wr ret
  space : Space (r.state l).cpu.external (reg (stage r l) 4) depth
  proc : reg (stage r l) 7 = Roles.procAddr slot
  address : reg (stage r l) 2 = buf
  count : reg (stage r l) 1 = asked
  cap : reg (stage r l) 3 = num (min asked.toNat Harness.chunkMax)
  ptr : reg (stage r l) (fileReg wr) = ofileAddr idx

private theorem fdNumber (h : fdOfile m slot fd = idx.val + 1) :
    (memLoad m (fdAddr slot fd) 16).setWidth 64 = num (idx.val+1) := by
  apply BitVec.eq_of_toNat_eq
  unfold fdOfile at h
  rw [BitVec.toNat_setWidth, h, num, BitVec.toNat_ofNat]

private theorem validMark (idx : Fin 128) :
    condHolds 3 (cmpSpec (((leaSpec 32 (num (idx.val+1) +
      (0xffffff7f#32).signExtend 64)).setWidth 64).setWidth 16) 0xff80) = true ∧
    (((num (idx.val+1)).setWidth 32 - 1).setWidth 64) = num idx.val ∧
    mergeGPR 8 1 (num idx.val) = 1 := by
  revert idx
  decide +kernel

private theorem lookupFile (o : Ordinary r)
    (h : Reached r k root (site wr 0x202535 0x20272e))
    (live : LiveTables (r.state k).cpu.external)
    (handle : fdOfile (r.state k).cpu.external slot fd = idx.val+1)
    (proc : reg (stage r k) 7 = Roles.procAddr slot) (arg : reg (stage r k) 6 = num fd.val) :
    Reached r (k+13) root (site wr 0x202579 0x202772) ∧ Still r k (k+13) ∧
    reg (stage r (k+13)) (fileReg wr) = ofileAddr idx ∧
    (∀ j, j ≠ 0 → j ≠ 6 → j ≠ 8 → j ≠ fileReg wr → reg (stage r (k+13)) j = reg (stage r k) j) := by
  obtain ⟨a,fl⟩ := compareFd o h (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have sm : cc (stage r (k+1)) 7 = false := by
    rw [cc,fl,arg,cmpSpec_ja]
    have hf := fd.isLt
    rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by change ¬ 31 < fd.val; omega)
  have b := cond8 o a.dest 7 0x16 false sm (by cases wr <;> (constructor; decide; decide; kernel_rfl))
    (by cases wr <;> decide)
  have bounds := fdAddr_bounds slot fd
  have front := a.still.trans b.still
  have c := movzwlStep o b.dest 6 (.sib 7 (some 6) 2 (.d32 0x308)) (by decide) rfl rfl
    (by cases wr <;> (constructor; decide; decide; kernel_rfl)) (a := fdAddr slot fd)
    (by
      change reg (stage r (k+2)) 7 + (reg (stage r (k+2)) 6 <<< 2) + 0x308 = _
      rw [b.regs,a.regs,proc,b.regs,a.regs,arg,fd_sib_addr])
    ((live.flow (P := fun _ => False) (.plain front)).backed (by omega) (by omega))
  have ord : reg (stage r (k+3)) 6 = num (idx.val+1) := c.val.trans (by
    rw [stillMemLoadEq front _ _ (by omega), fdNumber handle])
  have f := bias o c.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  obtain ⟨g,test⟩ := compareIndex o f.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  obtain ⟨valid,dec,mark⟩ := validMark idx
  have inRange : cc (stage r (k+5)) 3 = true := by
    rw [cc,test,f.val,ord]
    exact valid
  have z := cond8 o g.dest 3 0x0c true inRange (by cases wr <;> (constructor; decide; decide; kernel_rfl))
    (by cases wr <;> decide)
  have dest : Reached r (k+6) root (site wr 0x20255d 0x202756) := by cases wr <;> exact z.dest
  have u := decIndex o dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have index : reg (stage r (k+7)) 6 = num idx.val := by
    rw [u.val,lo,z.regs,g.regs,f.other 6 (by decide),ord,dec]
  have v := triple o u.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have w : Changed r (k+8) root (site wr 0x20256b 0x202764) (fileReg wr)
      ((reg (stage r (k+8)) 0 <<< 3)+0x211d60) := by
    cases wr
    · exact lea64Step o v.dest 0x4c (by decide) 4 (.abs (some 0) 3 0x211d60) (by decide)
        rfl rfl (by constructor; decide; decide; kernel_rfl)
    · exact lea64Step o v.dest 0x4c (by decide) 6 (.abs (some 0) 3 0x211d60) (by decide)
        rfl rfl (by constructor; decide; decide; kernel_rfl)
  have y := fdMark o w.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have one : reg (stage r (k+10)) 6 = 1 := by
    rw [y.val,w.other 6 (by cases wr <;> decide),v.other 6 (by decide),index,mark]
  have e := clearResult o y.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  obtain ⟨d,flag⟩ := Low.marked o e.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
    ((e.other 6 (by decide)).trans one)
  have branch := cond32 o d.dest 4 (if wr then 0x147 else 0x10d) false flag
    (by cases wr <;> (constructor; decide; decide; kernel_rfl)) (by cases wr <;> decide)
  refine ⟨?_, front.trans ((c.still.trans f.still).trans ((g.still.trans z.still).trans
    ((u.still.trans v.still).trans (w.still.trans (y.still.trans
    (e.still.trans (d.still.trans branch.still))))))),?_,?_⟩
  · cases wr <;> exact branch.dest
  · rw [branch.regs,d.regs,e.other _ (by cases wr <;> decide),y.other _ (by cases wr <;> decide),
      w.val,v.val,index,ofile_index_addr]
  · intro j n0 n6 n8 nf
    rw [branch.regs,d.regs,e.other _ n0,y.other _ n6,w.other _ nf,v.other _ n0,u.other _ n6,
      z.regs,g.regs,f.other _ n8,c.other _ n6,b.regs,a.regs]

theorem selectFile (o : Ordinary r) (s : FileEntry r k root ret wr depth slot fd idx buf asked) :
    FilePath r k (k+pushes wr+18) root ret (site wr 0x202589 0x202782)
      wr depth slot idx buf asked := by
  have a : Prepared r k (k+pushes wr+2) root (site wr 0x202535 0x20272e) ret wr depth := by
    cases wr
    · exact readStart (depth := depth) o s.toEntering
    · exact writeStart (depth := depth) o s.toEntering
  have bounds := fdAddr_bounds slot fd
  have handle : fdOfile (r.state (k+pushes wr+2)).cpu.external slot fd = idx.val+1 := by
    unfold fdOfile
    rw [staticLoad a.over.frame _ _ (by omega)]
    exact s.handle
  obtain ⟨dest0,steps,ptr,pre⟩ := lookupFile (wr := wr) o a.dest (staticLive a.over.frame s.tables)
    handle ((a.regs 7 (by decide) (by decide) (by decide)).trans s.proc)
    ((a.regs 6 (by decide) (by decide) (by decide)).trans s.arg)
  obtain ⟨dest,cap,count,keep⟩ := sizeBound (wr := wr) o dest0
  have go := steps.trans cap
  have fixed (j : BitVec 5) (n0 : j ≠ 0) (n3 : j ≠ 3) (n6 : j ≠ 6)
      (n8 : j ≠ 8) (nf : j ≠ fileReg wr) :
      reg (stage r (k+pushes wr+18)) j = reg (stage r (k+pushes wr+2)) j :=
    (keep j n3).trans (pre j n0 n6 n8 nf)
  have hold : wr = true → Pipes.Upper r (k+pushes wr+2) (k+pushes wr+18) := by
    intro eq j hj
    obtain ⟨a0,a3,a6,a8,af⟩ :=
      (by decide +kernel : ∀ j : BitVec 5, Pipes.upper j →
        j ≠ 0 ∧ j ≠ 3 ∧ j ≠ 6 ∧ j ≠ 8 ∧ j ≠ fileReg true) j hj
    exact fixed j a0 a3 a6 a8 (by rw [eq]; exact af)
  have one := (pre 1 (by decide) (by decide) (by decide) (by cases wr <;> decide)).trans
    ((a.regs 1 (by decide) (by decide) (by decide)).trans s.count)
  have stack := fixed 4 (by decide) (by decide) (by decide) (by decide) (by cases wr <;> decide)
  refine ⟨dest,a.over.trans (.plain go),go.high.trans a.high,
    a.stack.keep ⟨.plain go.frame,stack⟩ hold,?_,?_,?_,(keep 1 (by decide)).trans one,?_,
    (keep _ (by cases wr <;> decide)).trans ptr⟩
  · rw [stack]
    exact a.space.move fun _ c => c.transport go.frame
  · exact (fixed 7 (by decide) (by decide) (by decide) (by decide)
      (by cases wr <;> decide)).trans ((a.regs 7 (by decide) (by decide) (by decide)).trans s.proc)
  · exact (fixed 2 (by decide) (by decide) (by decide) (by decide)
      (by cases wr <;> decide)).trans ((a.regs 2 (by decide) (by decide) (by decide)).trans s.address)
  · exact count.trans (congrArg (fun x => num (amount x)) one)

end Ramfs

namespace Ramfs

variable {r : KernelRun} {k l t n depth : Nat} {root ret pc pc' : Word}
  {slot : Fin 16} {fd : Fin 32} {idx : Fin 128} {wr : Bool} {buf asked : Word}

private theorem FilePath.keep (s : FilePath r k l root ret pc wr depth slot idx buf asked)
    (go : Still r l t) (dest : Reached r t root pc')
    (kept : ∀ j, j ≠ 0 → j ≠ 6 → reg (stage r t) j = reg (stage r l) j) :
    FilePath r k t root ret pc' wr depth slot idx buf asked := by
  have sp := kept 4 (by decide) (by decide)
  refine ⟨dest,s.over.trans (.plain go),go.high.trans s.high,
    s.stack.keep ⟨.plain go.frame,sp⟩ ?_,?_,(kept 7 (by decide) (by decide)).trans s.proc,
    (kept 2 (by decide) (by decide)).trans s.address,(kept 1 (by decide) (by decide)).trans s.count,
    (kept 3 (by decide) (by decide)).trans s.cap,
    (kept _ (by cases wr <;> decide) (by cases wr <;> decide)).trans s.ptr⟩
  · intro _ j hj
    obtain ⟨h0,_,_,h6,_,_⟩ := Pipes.upper_regs j hj
    exact kept j h0 h6
  · rw [sp]
    exact s.space.move fun _ c => c.transport go.frame

def flagsAddr (idx : Fin 128) := ofileAddr idx + 12
def flagsWord (m : Ram) (idx : Fin 128) := memLoad m (flagsAddr idx) 32
def flagsByte (m : Ram) (idx : Fin 128) := memLoad m (flagsAddr idx) 8

private theorem flags_val (idx : Fin 128) : (flagsAddr idx).toNat = (ofileAddr idx).toNat + 12 :=
  Pipes.small_add (a := ofileAddr idx) (i := 12) (by have := ofileAddr_bounds idx; omega)

theorem readMode (o : Ordinary r) (s : FileEntry r k root ret false depth slot fd idx buf asked) :
    FilePath r k (k+32) root ret
      (if flagsWord (r.state k).cpu.external idx &&& 3 = 1 then 0x20267f else 0x202695)
      false depth slot idx buf asked := by
  have path : FilePath r k (k+25) root ret 0x202589 false depth slot idx buf asked := selectFile o s
  have live := staticLive path.over.frame s.tables
  have bounds := ofileAddr_bounds idx
  have four := ofile4_toNat idx
  have twelve := flags_val idx
  have file : reg (stage r (k+25)) 12 = ofileAddr idx := path.ptr
  have a := loadField o path.dest 0 (.sib 12 none 0 (.d8 4)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl) (x := ofileAddr idx + 4)
    (by change reg (stage r (k+25)) 12 + 4 = _; rw [file]) (live.backed (by omega) (by omega))
  have val : reg (stage r (k+26)) 0 = 1 := a.val.trans (by
    rw [num_word_eq_memLoad32,staticLoad path.over.frame _ _ (by omega)]
    change (ofileKind _ idx).setWidth 64 = _
    rw [s.file]; rfl)
  obtain ⟨b,tb⟩ := cmpKind o a.dest 0xf8 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+27)) = cmpSpec (lo (stage r (k+26)) 0) 1 at tb
  have c : Retained r (k+27) root 0x202672 :=
    cond32 o b.dest 4 0xdb true (by rw [cc,tb,lo,val]; rfl)
      (by constructor; decide; decide; kernel_rfl) (by decide)
  have before := (a.still.trans b.still).trans c.still
  have frame := path.over.trans (.plain before)
  have d := loadField o c.dest 0 (.sib 12 none 0 (.d8 12)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl) (x := flagsAddr idx)
    (by change reg (stage r (k+28)) 12 + 12 = _
        rw [c.regs,b.regs,a.other 12 (by decide),file]; rfl)
    ((staticLive frame.frame s.tables).backed (by omega) (by omega))
  have e : Changed r (k+29) root 0x20267a 0 ((lo (stage r (k+29)) 0 &&& 3).setWidth 64) :=
    and32Imm o d.dest 0xe0 3 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have flags : lo (stage r (k+30)) 0 = flagsWord (r.state k).cpu.external idx &&& 3 := by
    have loaded : reg (stage r (k+29)) 0 = num (ramReadU32 (r.state (k+28)).cpu.external (flagsAddr idx)).toNat := d.val
    unfold lo flagsWord
    rw [e.val,lo_of_setWidth64,lo,loaded,num_word_eq_memLoad32,lo_of_setWidth64,
      staticLoad frame.frame _ _ (by omega)]
  obtain ⟨f,tf⟩ := cmpKind o e.dest 0xf8 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have branch : cc (stage r (k+31)) 5 = !(flagsWord (r.state k).cpu.external idx &&& 3 == 1) := by
    rw [cc,tf,condHolds_5,cmpSpec_ZF]
    change (!(lo (stage r (k+30)) 0 == 1)) = _
    rw [flags]
  have g := cond8 o f.dest 5 0x16 _ branch (by constructor; decide; decide; kernel_rfl) (by decide)
  have go := before.trans (((d.still.trans e.still).trans f.still).trans g.still)
  apply path.keep go
  · split
    · rename_i eq
      have dest := g.dest
      rw [beq_iff_eq.mpr eq] at dest
      exact dest
    · rename_i ne
      have dest := g.dest
      rw [beq_eq_false_iff_ne.mpr ne] at dest
      exact dest
  · intro j j0 _
    rw [g.regs,f.regs,e.other j j0,d.other j j0,c.regs,b.regs,a.other j j0]

theorem writeMode (o : Ordinary r) (s : FileEntry r k root ret true depth slot fd idx buf asked) :
    FilePath r k (k+27) root ret
      (if flagsByte (r.state k).cpu.external idx &&& 3 = 0 then 0x2028b9 else 0x2027ec)
      true depth slot idx buf asked ∧ reg (stage r (k+27)) 0 = 0xfffffffffffffff7 := by
  have path : FilePath r k (k+21) root ret 0x202782 true depth slot idx buf asked := selectFile o s
  have live := staticLive path.over.frame s.tables
  have bounds := ofileAddr_bounds idx
  have four := ofile4_toNat idx
  have twelve := flags_val idx
  have file : reg (stage r (k+21)) 14 = ofileAddr idx := path.ptr
  have a := loadField o path.dest 6 (.base 14 (.d8 4)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl) (x := ofileAddr idx + 4)
    (by change reg (stage r (k+21)) 14 + 4 = _; rw [file]) (live.backed (by omega) (by omega))
  have val : reg (stage r (k+22)) 6 = 1 := a.val.trans (by
    rw [num_word_eq_memLoad32,staticLoad path.over.frame _ _ (by omega)]
    change (ofileKind _ idx).setWidth 64 = _
    rw [s.file]; rfl)
  have b := writeDefault o a.dest
  obtain ⟨c,tc⟩ := cmpKind o b.dest 0xfe 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  change flags (stage r (k+24)) = cmpSpec (lo (stage r (k+23)) 6) 1 at tc
  have d : Retained r (k+24) root 0x2027e1 :=
    cond8 o c.dest 4 0x4f true (by rw [cc,tc,lo,b.other 6 (by decide),val]; rfl)
      (by constructor; decide; decide; kernel_rfl) (by decide)
  have before := ((a.still.trans b.still).trans c.still).trans d.still
  have frame := path.over.trans (.plain before)
  obtain ⟨e,te⟩ := testMem8Imm8RexStep o d.dest 0x41 (by decide) (.base 14 (.d8 12))
    (by decide) rfl rfl 3 (by constructor; decide; decide; kernel_rfl) (a := flagsAddr idx)
    (by change reg (stage r (k+25)) 14 + 12 = _
        rw [d.regs,c.regs,b.other 14 (by decide),a.other 14 (by decide),file]; rfl)
    ((staticLive frame.frame s.tables).backed (by omega) (by omega))
  rw [staticLoad frame.frame _ _ (by omega)] at te
  change cc (stage r (k+26)) 4 = decide (flagsByte (r.state k).cpu.external idx &&& 3 = 0) at te
  have f := cond32 o e.dest 4 0xcd _ te (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨path.keep (before.trans (e.still.trans f.still)) ?_ ?_,?_⟩
  · have dest := f.dest
    split
    · rename_i eq; rw [decide_eq_true eq] at dest; exact dest
    · rename_i ne; rw [decide_eq_false ne] at dest; exact dest
  · intro j j0 j6
    rw [f.regs,e.regs,d.regs,c.regs,b.other j j0,a.other j j6]
  · rw [f.regs,e.regs,d.regs,c.regs,b.val]

structure FileReturn (r : KernelRun) (k l : Nat) (root ret result : Word) : Prop where
  dest : Reached r l root ret
  ptr : reg (stage r l) 4 = reg (stage r k) 4 + 8
  answer : reg (stage r l) 0 = result
  saved : ∀ j, callee j → j ≠ 4 → reg (stage r l) j = reg (stage r k) j
  over : Pipes.Over r k l

theorem sys_write_rdonly (o : Ordinary r) (s : FileEntry r k root ret true depth slot fd idx buf asked)
    (bad : flagsByte (r.state k).cpu.external idx &&& 3 = 0) :
    FileReturn r k (k+31) root ret 0xfffffffffffffff7 := by
  obtain ⟨path,ax⟩ := writeMode o s
  rw [ite_eq_left bad] at path
  have back := path.stack.write o path.dest
  exact ⟨back.dest, back.ptr, back.answer.trans ax, back.saved, path.over.trans (.plain back.steps)⟩

theorem sys_read_wronly (o : Ordinary r) (s : FileEntry r k root ret false depth slot fd idx buf asked)
    (bad : flagsWord (r.state k).cpu.external idx &&& 3 = 1) :
    FileReturn r k (k+41) root ret 0xfffffffffffffff7 := by
  have path := readMode o s
  rw [ite_eq_left bad] at path
  have neg : Changed r (k+32) root 0x202686 0 0xfffffffffffffff7 :=
    Trap.mov64Imm32Step o path.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff7
      (by constructor; decide; decide; kernel_rfl)
  have next := path.keep neg.still neg.dest (fun j j0 _ => neg.other j j0)
  have back := next.stack.read o next.dest
  exact ⟨back.dest, back.ptr, back.answer.trans neg.val, back.saved, next.over.trans (.plain back.steps)⟩

end Ramfs

namespace Ramfs
open Startup Startup.Window
open _root_.JobChannel.HTTPS.Agent.Low.Transfer
  (CopyContext copyCost stackStatic)
variable {r : KernelRun} {k l t n depth : Nat} {root ret pc sp : Word}
  {slot : Fin 16} {fd : Fin 32} {idx : Fin 128} {wr : Bool} {buf asked : Word}
  {live : Present}

def initialCallPC (wr : Bool) : Word := if wr then 0x205970 else 0x205890
def initialBackPC (wr : Bool) : Word := if wr then 0x2027f9 else 0x2026ab
def acceptedPC (wr : Bool) : Word := if wr then 0x20280c else 0x2026ba
def rejectedPC (wr : Bool) : Word := if wr then 0x2028b9 else 0x202686

structure FileCall (r : KernelRun) (k l : Nat) (root ret sp : Word) (wr : Bool)
    (slot : Fin 16) (idx : Fin 128) (buf : Word) (n : Nat) (depth : Nat) : Prop where
  seen : AtCall r l root (initialCallPC wr) (initialBackPC wr) sp (Roles.procAddr slot)
    (if wr then 0x629980 else buf) (if wr then buf else num n) (if wr then num n else 1)
  over : Pipes.Over r k l
  high : Held r k l
  room : Space (r.state l).cpu.external sp depth
  count : reg (stage r l) 3 = num n
  ptr : reg (stage r l) (fileReg wr) = ofileAddr idx
  process : wr = false → reg (stage r l) 15 = Roles.procAddr slot
  dest : wr = false → reg (stage r l) 14 = buf
  resume : ∀ t, Pipes.Back r l t root (initialBackPC wr) sp → Returning r k t wr ret

theorem restoreCaller {before : Nat}
    (s : Returning r k before wr ret) (step : Pipes.Above (r.state l).cpu.external
      (r.state before).cpu.external (reg (stage r before) 4))
    (saved : wr = true → Pipes.Upper r before l)
    (back : Pipes.Back r l t root pc (reg (stage r before) 4 - 8)) : Returning r k t wr ret := by
  have above := back.stack
  have ptr := back.ptr
  rw [BitVec.sub_add_cancel] at above ptr
  refine s.keep ⟨step.trans above,ptr⟩ (fun eq => (saved eq).trans ?_)
  intro j hj
  have except : ∀ j : BitVec 5, Pipes.upper j → callee j ∧ j ≠ 4 := by decide +kernel
  exact back.keep j (except j hj).1 (except j hj).2

theorem fileWriteCall (o : Ordinary r) (s : FileEntry r k root ret true (depth+1) slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0) :
    FileCall r k (k+30) root ret (reg (stage r (k+27)) 4 - 8) true slot idx buf (amount asked) depth := by
  obtain ⟨path,_⟩ := writeMode o s
  rw [ite_eq_right ok] at path
  have d : Changed r (k+27) root 0x2027f1 6 0x629980 :=
    mov32Imm32Step o path.dest 0xbe (by unfold MovImmOpcode; decide) 0x629980
      (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+28) root 0x2027f4 1 (reg (stage r (k+28)) 3) :=
    mov64RRStep o d.dest 0x48 0xd9 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have prior := d.still.trans c.still
  have space := path.space.move (mem' := (r.state (k+29)).cpu.external) fun _ x => x.transport prior.frame
  have push : Pushed r (k+29) root 0x205970 (reg (stage r (k+27)) 4-8) 0x2027f9 :=
    call o c.dest (by rw [c.other 4 (by decide),d.other 4 (by decide)])
      space.fst 0x3177 (by constructor; decide; decide; kernel_rfl) (by decide)
  have kept (j : BitVec 5) (j4 : j ≠ 4) (j1 : j ≠ 1) (j6 : j ≠ 6) :
      reg (stage r (k+30)) j = reg (stage r (k+27)) j := by
    rw [push.regs _ j4,c.other _ j1,d.other _ j6]
  refine ⟨⟨push.dest,push.ptr,push.keep space.fst,push.top,
    (kept 7 (by decide) (by decide) (by decide)).trans path.proc,?_,
    (kept 2 (by decide) (by decide) (by decide)).trans path.address,?_⟩,
    (path.over.trans (.plain prior)).trans push.over,push.high.trans (prior.high.trans path.high),
    space.rest.move (fun _ x => push.keep x),
    (kept 3 (by decide) (by decide) (by decide)).trans path.cap,
    (kept 14 (by decide) (by decide) (by decide)).trans path.ptr,
    (by intro e; cases e),(by intro e; cases e),?_⟩
  · rw [push.regs 6 (by decide),c.other 6 (by decide),d.val]; rfl
  · rw [push.regs 1 (by decide),c.val,d.other 3 (by decide),path.cap]; rfl
  · intro t back
    refine restoreCaller path.stack (spillAway push prior) ?_ back
    intro _ j hj
    rcases hj with rfl | rfl | rfl <;> exact kept _ (by decide) (by decide) (by decide)

theorem fileReadCall (o : Ordinary r) (s : FileEntry r k root ret false (depth+1) slot fd idx buf asked)
    (ok : flagsWord (r.state k).cpu.external idx &&& 3 ≠ 1) :
    FileCall r k (k+38) root ret (reg (stage r (k+32)) 4 - 8) false slot idx buf (amount asked) depth := by
  have path := readMode o s
  rw [ite_eq_right ok] at path
  have a : Changed r (k+32) root 0x202698 15 (reg (stage r (k+32)) 7) :=
    mov64RRStep o path.dest 0x49 0xff (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (k+33) root 0x20269b 14 (reg (stage r (k+33)) 2) :=
    mov64RRStep o a.dest 0x49 0xd6 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+34) root 0x20269e 6 (reg (stage r (k+34)) 2) :=
    mov64RRStep o b.dest 0x48 0xd6 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have d : Changed r (k+35) root 0x2026a1 2 (reg (stage r (k+35)) 3) :=
    mov64RRStep o c.dest 0x48 0xda (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have e : Changed r (k+36) root 0x2026a6 1 1 :=
    mov32Imm32Step o d.dest 0xb9 (by unfold MovImmOpcode; decide) 1
      (by constructor; decide; decide; kernel_rfl)
  have prior := (((a.still.trans b.still).trans c.still).trans d.still).trans e.still
  have space := path.space.move (mem' := (r.state (k+37)).cpu.external) fun _ x => x.transport prior.frame
  have kept (j : BitVec 5) (j1 : j ≠ 1) (j2 : j ≠ 2) (j6 : j ≠ 6) (j14 : j ≠ 14) (j15 : j ≠ 15) :
      reg (stage r (k+37)) j = reg (stage r (k+32)) j := by
    rw [e.other _ j1,d.other _ j2,c.other _ j6,b.other _ j14,a.other _ j15]
  have push : Pushed r (k+37) root 0x205890 (reg (stage r (k+32)) 4-8) 0x2026ab :=
    call o e.dest (by rw [kept 4 (by decide) (by decide) (by decide) (by decide) (by decide)])
      space.fst 0x31e5 (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨⟨push.dest,push.ptr,push.keep space.fst,push.top,?_,?_,?_,?_⟩,
    (path.over.trans (.plain prior)).trans push.over,push.high.trans (prior.high.trans path.high),
    space.rest.move (fun _ x => push.keep x),?_,?_,?_,?_,?_⟩
  · rw [push.regs 7 (by decide),kept 7 (by decide) (by decide) (by decide) (by decide) (by decide),path.proc]
  · rw [push.regs 6 (by decide),e.other 6 (by decide),d.other 6 (by decide),c.val,
      b.other 2 (by decide),a.other 2 (by decide),path.address]; rfl
  · rw [push.regs 2 (by decide),e.other 2 (by decide),d.val,c.other 3 (by decide),
      b.other 3 (by decide),a.other 3 (by decide),path.cap]; rfl
  · rw [push.regs 1 (by decide),e.val]; rfl
  · rw [push.regs 3 (by decide),kept 3 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact path.cap
  · change reg _ 12 = _
    rw [push.regs 12 (by decide),kept 12 (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact path.ptr
  · intro _
    rw [push.regs 15 (by decide),e.other 15 (by decide),d.other 15 (by decide),
      c.other 15 (by decide),b.other 15 (by decide),a.val,path.proc]
  · intro _
    rw [push.regs 14 (by decide),e.other 14 (by decide),d.other 14 (by decide),
      c.other 14 (by decide),b.val,a.other 2 (by decide),path.address]
  · intro t back
    exact restoreCaller path.stack (spillAway push prior) (by intro eq; cases eq) back

theorem afterCheck (wr : Bool) (o : Ordinary r) (h : Reached r l root (initialBackPC wr)) :
    Resumed r l (l+4) root (if reg (stage r l) 0 = 0 then acceptedPC wr else rejectedPC wr) := by
  have a : Changed r l root (initialBackPC wr+3) 1 (reg (stage r l) 0) :=
    mov64RRStep o h 0x48 0xc1 (by decide) rfl (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have b : Changed r (l+1) root (initialBackPC wr+3+7) 0 0xfffffffffffffff2 :=
    Trap.mov64Imm32Step o a.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff2
      (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  obtain ⟨c,flag⟩ := isEmpty1 o b.dest (by cases wr <;> (constructor; decide; decide; kernel_rfl))
  have neg : cc (stage r (l+3)) 5 = decide (reg (stage r l) 0 ≠ 0) := by
    rw [cc,condHolds_5,←condHolds_4,←cc,flag,b.other 1 (by decide),a.val]
    simp
  have e : Retained r (l+3) root (if reg (stage r l) 0 = 0 then acceptedPC wr else rejectedPC wr) := by
    cases wr
    · have j := cond8 o c.dest 5 0xcc _ neg (by constructor; decide; decide; kernel_rfl) (by decide)
      split
      · rename_i eq; rw [decide_eq_false (fun ne => ne eq)] at j; exact j
      · rename_i ne; rw [decide_eq_true ne] at j; exact j
    · have j := cond32 o c.dest 5 0xad _ neg (by constructor; decide; decide; kernel_rfl) (by decide)
      split
      · rename_i eq; rw [decide_eq_false (fun ne => ne eq)] at j; exact j
      · rename_i ne; rw [decide_eq_true ne] at j; exact j
  refine ⟨((a.still.trans b.still).trans c.still).trans e.still,e.dest,?_,
    (e.regs 0).trans ((c.regs 0).trans b.val)⟩
  intro j hc
  have ne : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hc
  have one : j ≠ 1 := by rintro rfl; exact (by decide : ¬callee 1) hc
  exact (e.regs j).trans ((c.regs j).trans ((b.other j ne).trans (a.other j one)))

theorem checkRestore (h : Returning r k l wr ret) (c : Resumed r l t root pc) :
    Returning r k t wr ret := by
  refine h.keep ⟨.plain c.still.frame,c.regs 4 (by decide)⟩ ?_
  intro _ j hj
  exact c.regs _ ((by decide +kernel : ∀ j : BitVec 5, Pipes.upper j → callee j) j hj)

theorem faultReturn (o : Ordinary r)
    (a : FileCall r k l root ret sp wr slot idx buf n depth)
    (bk : Pipes.Back r l t root (initialBackPC wr) sp)
    (ax : reg (stage r t) 0 = 0xfffffffffffffff2) (flow : Flow r l t (StackPart sp)) :
    FileReturn r k (t+4+(if wr then 4 else 8)) root ret 0xfffffffffffffff2 := by
  have res := afterCheck wr o bk.dest
  rw [ite_eq_right (by rw [ax]; decide)] at res
  have caller := checkRestore (a.resume _ bk) res
  have over := (a.over.trans (stackStatic flow)).trans (.plain res.still)
  have endAt : Unwound r k (t+4) (t+4+(if wr then 4 else 8)) root ret (reg (stage r (t+4)) 0) := by
    cases wr
    · exact caller.read o res.dest
    · exact caller.write o res.dest
  exact ⟨endAt.dest,endAt.ptr,endAt.answer.trans res.fault,endAt.saved,over.trans (.plain endAt.steps)⟩

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l t n : Nat} {root ret : Word}
  {slot : Fin 16} {fd : Fin 32} {idx : Fin 128} {buf asked : Word}
  {live : Present}

theorem flowWaits {P : Word → Prop} (h : Flow r (k+n) (k+l) P)
    (off : ∀ d : Harness.Pipe, ∀ x : Word, (Pipes.base d).toNat ≤ x.toNat →
      x.toNat < (Pipes.base d).toNat + 4120 → ¬ P x)
    (ok : Pipes.Frames r k n) : Pipes.Waits r k n l := by
  have le : n ≤ l := Nat.le_of_add_le_add_left h.order
  have walk (i : Nat) (lo : n ≤ i) (hi : i ≤ l) : Pipes.Waits r k n i := by
    induction lo with
    | refl => exact .refl ok
    | @step j lj ih =>
      have prev := ih (by omega)
      have hjlo : n ≤ j := lj
      have stay := fun d => Channel.flowStationary h d (off d) (k+j) (by omega) (by omega)
      exact prev.add (.of_all prev.frames stay) (h.quiet (k+j) (by omega) (by omega))
  exact walk l le (Nat.le_refl _)

structure WriteInput (r : KernelRun) (k n : Nat) (root ret : Word) (slot : Fin 16)
    (idx : Fin 128) (buf : Word) (len : Nat) : Prop where
  dest : Reached r (k+n) root 0x20280c
  stack : Returning r k (k+n) true ret
  count : reg (stage r (k+n)) 3 = num len
  ptr : reg (stage r (k+n)) 14 = ofileAddr idx
  bytes : ∀ j < len, (r.state (k+n)).cpu.external[Pipes.scratch j]? =
    (r.state k).cpu.external[Transfer.userByte slot buf j]?
  lower : ∀ x : Word, x.toNat < 0x629980 →
    (r.state (k+n)).cpu.external[x]? = (r.state k).cpu.external[x]?
  high : High (r.state (k+n)).cpu.external (r.state k).cpu.external
  fixed : fixedPart (stage r (k+n)) = fixedPart (stage r k)
  room : Space (r.state (k+n)).cpu.external (reg (stage r (k+n)) 4) 18
  waits : Pipes.Frames r k 0 → Pipes.Waits r k 0 n

theorem sys_write_input {d : Harness.Pipe} (o : Ordinary r)
    (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0) (pos : 0 < amount asked)
    (ctx : Transfer.CopyContext r k root slot live buf (amount asked))
    (area : Pipes.Area (r.state k).cpu.external d) :
    WriteInput r k (30 + Transfer.copyCost buf (amount asked) + 4) root ret slot idx buf (amount asked) := by
  have a := fileWriteCall (depth := 17) o s ok
  have cap := amount_bound asked
  have batch := Transfer.fromBatch slot ctx.span cap (a.over.frame.area area)
    (ctx.resident.move ctx.span a.high.ram)
  obtain ⟨bk,ax,mv⟩ := Transfer.procedure (d := false) (buf := buf) (n := amount asked)
    o a.seen (by decide) (a.room.limit (by decide)) (ctx.map.keep a.high) (ctx.words.move a.over.frame)
    (Transfer.keptTables a.high.ram ctx.sparse) ctx.span pos cap batch (Transfer.fromBegins slot buf)
  have res := afterCheck true o bk.dest
  rw [ite_eq_left ax] at res
  constructor <;> try rw [← Nat.add_assoc k (30 + Transfer.copyCost buf (amount asked)), ← Nat.add_assoc k 30]
  · exact res.dest
  · exact checkRestore (a.resume _ bk) res
  · rw [res.regs 3 (by decide),bk.keep 3 (by decide) (by decide),a.count]
  · rw [res.regs 14 (by decide),bk.keep 14 (by decide) (by decide)]
    exact a.ptr
  · intro j hj
    have loc := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap)
    unfold Harness.chunkMax at cap
    rw [res.still.frame _ (by omega),mv.copied j hj]
    exact a.high.ram _ (.inr (Transfer.userByte_bounds slot ctx.span hj).1)
  · intro x hx
    rw [res.still.frame _ (by omega),mv.flow.frame _ (.inl (by omega)) ?_,a.over.frame _ (by omega)]
    rintro (hs | ⟨j,hj,rfl⟩)
    · have := hs.1; omega
    · have := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap); omega
  · intro x hx
    rw [res.still.high.ram x hx,mv.flow.frame x (.inr hx) ?_,a.high.ram x hx]
    have top := a.seen.cell.hi
    unfold remoteByte at hx
    rintro (stk | ⟨j,hj,rfl⟩)
    · have := stk.2; omega
    · have := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap)
      unfold Harness.chunkMax at cap
      omega
  · exact res.still.high.fixed.trans (mv.flow.fixed.trans a.high.fixed)
  · rw [res.regs 4 (by decide),bk.ptr,BitVec.sub_add_cancel]
    have mem := fun x (c : Cell (r.state (k+30)).cpu.external x) =>
      (mv.flow.cell c).transport res.still.frame
    exact ⟨mem _ a.seen.cell,a.room.move mem⟩
  · intro start
    have head := Pipes.Over.wait (k:=k) (n:=0) (t:=30) a.over start
    have mid : Pipes.Waits r k 30 (30 + Transfer.copyCost buf (amount asked)) := by
      refine flowWaits (P := fun x => StackPart (reg (stage r (k+27)) 4 - 8) x ∨ Direct.Seen Pipes.scratch (amount asked) x) ?_ ?_ head.frames
      · rw [← Nat.add_assoc]; exact mv.flow
      · intro e x _ hx
        have bound := Pipes.baseLow e
        rintro (hs | ⟨j,hj,rfl⟩)
        · have := hs.1; omega
        · have := Pipes.scratchVal (Nat.lt_of_lt_of_le hj cap); omega
    exact (head.trans mid).trans (Pipes.Waits.plain mid.frames (by rw [← Nat.add_assoc k (30 + Transfer.copyCost buf (amount asked)), ← Nat.add_assoc k 30]; exact res.still))

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret sp st buf : Word} {slot : Fin 16} {idx : Fin 128} {i : Slot}

private theorem sameStat {m m' m₀ : Ram} (rec0 : StatRecord m m' st i)
    (eq : ∀ x : Word, x.toNat < 0x629300 → m[x]? = m₀[x]?) :
    StatRecord m₀ m' st i := by
  have loc := inodeAt_val i
  have ib := i.isLt
  have same (x : Word) (n : Nat) (hi : x.toNat+n/8 ≤ 0x629300) : memLoad m x n = memLoad m₀ x n := by
    apply memLoad_eq_of_bytes
    intro j hj
    exact eq _ (by rw [Pipes.small_add (by omega)]; omega)
  have z8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  have z16 := Pipes.small_add (a:=inodeAt i) (i:=16) (by omega)
  have z20 := Pipes.small_add (a:=inodeAt i) (i:=20) (by omega)
  change (inodeAt i+8).toNat = _ at z8
  change (inodeAt i+16).toNat = _ at z16
  change (inodeAt i+20).toNat = _ at z20
  have md : mode m i = mode m₀ i := same _ _ (by omega)
  have sz : sizeWord m i = sizeWord m₀ i := same _ _ (by omega)
  refine ⟨rec0.dev,rec0.ino.trans (same _ _ (by omega)),rec0.kind.trans md,
    rec0.uid.trans (same _ _ (by omega)),?_⟩
  rw [rec0.size,statSize,md,sz]; rfl

theorem sys_fstat_inode (o : Ordinary r) (h : Reached r k root 0x202c62)
    (live : Resident (r.state k).cpu.external) (tables : LiveTables (r.state k).cpu.external)
    (ptr : reg (stage r k) 14 = ofileAddr idx)
    (kind : ofileKind (r.state k).cpu.external idx = 1 ∨ ofileKind (r.state k).cpu.external idx = 2)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (bp : reg (stage r k) 5 + (0xc8#8).signExtend 64 = st)
    (rsp : reg (stage r k) 4 = sp) (room : Space (r.state k).cpu.external sp 2)
    (area : StatBuffer (r.state k).cpu.external st (sp-8)) :
    ∃ l, Reached r l root 0x202c9b ∧ reg (stage r l) 4 = sp ∧
      reg (stage r l) 5 = reg (stage r k) 5 ∧ reg (stage r l) 3 = reg (stage r k) 3 ∧
      reg (stage r l) 7 = reg (stage r k) 15 ∧
      StatRecord (r.state k).cpu.external (r.state l).cpu.external st i ∧
      Flow r k l (fun x => StackPart sp x ∨ StatArea st x) ∧
      (∀ j, j=12 ∨ j=13 → reg (stage r l) j = reg (stage r k) j) := by
  have ib := ofileAddr_bounds idx
  have z4 := ofile4_toNat idx
  have z8 := ofile8_toNat idx
  have a : Changed r k root 0x202c66 0
      (num (ramReadU32 (r.state k).cpu.external (ofileAddr idx+4)).toNat) :=
    loadField o h 0 (.base 14 (.d8 4)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r k) 14 + 4 = _; rw [ptr]) (tables.backed (by omega) (by omega))
  have val : lo (stage r (k+1)) 0 = ofileKind (r.state k).cpu.external idx := by
    rw [lo,a.val,num_word_eq_memLoad32,lo_of_setWidth64]; rfl
  obtain ⟨b,_⟩ := dec32Step o a.dest 0xc8 rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨c,fc⟩ := cmpKind o b.dest 0xf8 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have ok : cc (stage r (k+3)) 7 = false := by
    have eb : reg (stage r (k+2)) 0 = (lo (stage r (k+1)) 0 - 1).setWidth 64 := b.val
    rw [cc,fc]
    change condHolds 7 (cmpSpec (lo (stage r (k+2)) 0) 1) = _
    rw [lo,eb,lo_of_setWidth64,val]
    rcases kind with eq|eq <;> rw [eq] <;> decide
  have d := cond8 o c.dest 7 0x12 _ ok (by constructor; decide; decide; kernel_rfl) (by decide)
  have first := ((a.still.trans b.still).trans c.still).trans d.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) : reg (stage r (k+4)) j = reg (stage r k) j := by
    rw [d.regs,c.regs,b.other j j0,a.other j j0]
  have e : Changed r (k+4) root 0x202c71 6
      (num (ramReadU32 (r.state (k+4)).cpu.external (ofileAddr idx+8)).toNat) :=
    loadField o d.dest 6 (.base 14 (.d8 8)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (k+4)) 14 + 8 = _; rw [keep 14 (by decide),ptr])
      ((tables.flow (P:=StackPart sp) (.plain first)).backed (by omega) (by omega))
  have f : Changed r (k+5) root 0x202c75 7 (reg (stage r (k+5)) 5 + (0xc8#8).signExtend 64) :=
    lea64Step o e.dest 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
  have before := (first.trans e.still).trans f.still
  have memory := room.move (mem':=(r.state (k+6)).cpu.external) (fun _ x => x.transport before.frame)
  have call0 : Pushed r (k+6) root 0x2037a0 (sp-8) 0x202c7a :=
    call o f.dest (by rw [f.other 4 (by decide),e.other 4 (by decide),keep 4 (by decide),rsp])
      memory.fst 0xb26 (by constructor; decide; decide; kernel_rfl) (by decide)
  have top := sub8Bound memory.fst
  have flow : Flow r k (k+7) (StackPart sp) := (Flow.plain before).trans (.push call0 top)
  have ent : Entering r (k+7) root 0x2037a0 0x202c7a 1 :=
    ⟨call0.dest,.start (by rw [call0.ptr]; exact memory.rest.move fun _ x => call0.keep x)
      (by rw [call0.ptr]; exact ⟨call0.keep call0.entry,call0.top⟩),by decide⟩
  have arg : lo (stage r (k+7)) 6 = BitVec.ofNat 32 i.val := by
    rw [lo,call0.regs 6 (by decide),f.other 6 (by decide),e.val,num_word_eq_memLoad32,
      lo_of_setWidth64,stillMemLoadEq first _ _ (by omega)]
    exact which
  have di : reg (stage r (k+7)) 7 = st := by
    rw [call0.regs 7 (by decide),f.val,e.other 5 (by decide),keep 5 (by decide),bp]
  have area' : StatBuffer (r.state (k+7)).cpu.external st (reg (stage r (k+7)) 4) := by
    rw [call0.ptr]
    exact ⟨area.lo,area.hi,area.away,fun x hx => flow.live x
      (.inl (Nat.lt_of_lt_of_le hx.2 area.hi)) (area.live x hx)⟩
  obtain ⟨l,res,stat⟩ := fill_stat_inode o ent i arg di (live.flow flow) area'
  have g : Changed r l root 0x202c7d 7 (reg (stage r l) 15) :=
    mov64RRStep o res.dest 0x4c 0xff (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have j := jump8 o g.dest 0x1c (by constructor; decide; decide; kernel_rfl) (by decide)
  have steps := g.still.trans j.still
  have final := sameStat (m₀:=(r.state k).cpu.external) stat (fun x hx =>
    flow.frame x (.inl (by omega)) (fun bad => by have := bad.1; omega))
  have inner := res.flow
  rw [call0.ptr] at inner
  refine ⟨l+2,j.dest,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [j.regs,g.other 4 (by decide),res.rsp,call0.ptr,BitVec.sub_add_cancel]
  · rw [j.regs,g.other 5 (by decide),res.callee 5 (by decide) (by decide),call0.regs 5 (by decide),
      f.other 5 (by decide),e.other 5 (by decide),keep 5 (by decide)]
  · rw [j.regs,g.other 3 (by decide),res.callee 3 (by decide) (by decide),call0.regs 3 (by decide),
      f.other 3 (by decide),e.other 3 (by decide),keep 3 (by decide)]
  · rw [j.regs,g.val,res.callee 15 (by decide) (by decide),call0.regs 15 (by decide),
      f.other 15 (by decide),e.other 15 (by decide),keep 15 (by decide)]
  · have hi := area.hi
    have z8 := Pipes.small_add (a:=st) (i:=8) (by omega)
    have z16 := Pipes.small_add (a:=st) (i:=16) (by omega)
    have z20 := Pipes.small_add (a:=st) (i:=20) (by omega)
    have z24 := Pipes.small_add (a:=st) (i:=24) (by omega)
    change (st+8).toNat = _ at z8
    change (st+16).toNat = _ at z16
    change (st+20).toNat = _ at z20
    change (st+24).toNat = _ at z24
    exact ⟨(stillMemLoadEq steps _ _ (by omega)).trans final.dev,
      (stillMemLoadEq steps _ _ (by omega)).trans final.ino,
      (stillMemLoadEq steps _ _ (by omega)).trans final.kind,
      (stillMemLoadEq steps _ _ (by omega)).trans final.uid,
      (stillMemLoadEq steps _ _ (by omega)).trans final.size⟩
  · refine ((flow.allow fun _ hx => .inl hx).trans (inner.allow ?_)).trans (.plain steps)
    rintro x (stack|area0)
    · exact .inl ⟨stack.1,by have := stack.2; omega⟩
    · exact .inr area0
  · intro q hq
    rcases hq with rfl|rfl <;>
      rw [j.regs,g.other _ (by decide),res.callee _ (by decide) (by decide),call0.regs _ (by decide),
        f.other _ (by decide),e.other _ (by decide),keep _ (by decide)]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret sp p : Word} {idx : Fin 128}

def seekLimit : Word := 0x7fffffffffffffff

theorem seek_threshold (delta : Word) (pos : 0 < delta.toInt) :
    (seekLimit ^^^ delta).toInt = 2^63 - 1 - delta.toInt := by
  have msb : delta.getLsbD 63 = false := by
    change delta.getLsbD (64-1) = false
    rw [← BitVec.msb_eq_getLsbD_last,BitVec.msb_eq_toInt,decide_eq_false (by omega)]
  have eq : seekLimit ^^^ delta = (~~~(delta.setWidth 63)).setWidth 64 := by
    change (BitVec.allOnes 63).setWidth 64 ^^^ delta = _
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_xor,BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes,
      BitVec.getLsbD_setWidth,BitVec.getLsbD_not,BitVec.getLsbD_setWidth,decide_eq_true hj]
    by_cases lt : j < 63
    · rw [decide_eq_true lt]; cases delta.getLsbD j <;> rfl
    · rw [decide_eq_false lt,show j = 63 by omega,msb]; rfl
  have bd := delta.isLt
  have small : delta.toNat < 2^63 := by
    rw [BitVec.toInt_eq_toNat_cond] at pos
    split at pos <;> omega
  rw [eq,BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth,BitVec.toNat_not,
    BitVec.toNat_setWidth,BitVec.toInt_eq_toNat_cond]
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega),ite_eq_left (by omega),ite_eq_left (by omega)]
  omega

def overflow (base delta : Word) : Prop :=
  0 < delta.toInt ∧ (seekLimit ^^^ delta).toInt < base.toInt

def seekOK (base delta : Word) : Prop :=
  0 ≤ base.toInt + delta.toInt ∧ base.toInt + delta.toInt < 2^63

instance (base delta : Word) : Decidable (seekOK base delta) := by unfold seekOK; infer_instance
instance (base delta : Word) : Decidable (overflow base delta) := by unfold overflow; infer_instance

theorem seek_guard (base delta : Word) (nonneg : 0 ≤ base.toInt) :
    (¬overflow base delta ∧ (base+delta).msb = false) ↔ seekOK base delta := by
  have b := base.toInt_lt
  have d := delta.toInt_lt
  have dn := delta.le_toInt
  have guard : overflow base delta ↔ 2^63 ≤ base.toInt + delta.toInt := by
    unfold overflow
    by_cases pos : 0 < delta.toInt
    · rw [seek_threshold delta pos]; omega
    · omega
  rw [guard,BitVec.msb_eq_toInt,decide_eq_false_iff_not]
  have safe (lt : base.toInt+delta.toInt < 2^63) :
      (base+delta).toInt = base.toInt+delta.toInt := by
    rw [BitVec.toInt_add]
    unfold Int.bmod
    dsimp only
    omega
  unfold seekOK
  constructor
  · rintro ⟨ng,ok⟩
    rw [safe (by omega)] at ok
    omega
  · rintro ⟨lo,hi⟩
    rw [safe hi]; omega

private theorem positiveTest (o : Ordinary r) (h : Reached r k root 0x202bcd) :
    Retained r k root 0x202bd0 ∧ cc (stage r (k+1)) 15 = decide (0 < (reg (stage r k) 2).toInt) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202bd0
    (test_r64_r64_effect_step 0x202bcd 0x48 0xd2 (by decide) rfl)
    (test_r64_r64_effect_exact 0x202bcd 0x48 0xd2 (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have hf : (testFlags (reg (stage r k) 2 &&& reg (stage r k) 2)).Allows (flags t) := e.flags
  rw [BitVec.and_self] at hf
  have z : (flags t).ZF = (reg (stage r k) 2 == 0) := hf.2.2.2.1
  have sign : (flags t).SF = (reg (stage r k) 2).msb := hf.2.2.2.2.1
  have over : (flags t).OF = false := hf.2.2.2.2.2
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [cc,(Fetched.result step o).next o]
  change condHolds 15 (flags t) = _
  rw [condHolds_15,z,sign,over,BitVec.msb_eq_toInt]
  by_cases eq : reg (stage r k) 2 = 0
  · rw [eq]; decide
  have ne : (reg (stage r k) 2).toInt ≠ 0 := fun e => eq (BitVec.eq_of_toInt_eq e)
  rw [beq_eq_false_iff_ne.mpr eq]
  by_cases neg : (reg (stage r k) 2).toInt < 0
  · rw [decide_eq_true neg,decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false neg,decide_eq_true (by omega)]; rfl

private theorem movLimit (o : Ordinary r) (h : Reached r k root 0x202bd4) :
    Changed r k root 0x202bde 8 seekLimit := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202bde
    (mov_r64_imm64_effect_step 0x202bd4 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x7fffffffffffffff)
    (mov_r64_imm64_effect_exact 0x202bd4 0x49 0xb8 (by decide) (by unfold MovImmOpcode; decide) 0x7fffffffffffffff)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.rip]; simp; exact ne) rfl

private theorem xorLimit (o : Ordinary r) (h : Reached r k root 0x202bde) :
    Changed r k root 0x202be1 8 (reg (stage r k) 8 ^^^ reg (stage r k) 2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202be1
    (xor_r64_r64_effect_step 0x202bde 0x49 0xd0 (by decide) rfl)
    (xor_r64_r64_effect_exact 0x202bde 0x49 0xd0 (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 8,.flags,.rip]; simp; exact ne) rfl

private theorem addSeek (o : Ordinary r) (h : Reached r k root 0x202bed) :
    Changed r k root 0x202bf0 1 (reg (stage r k) 1 + reg (stage r k) 2) ∧
    cc (stage r (k+1)) 8 = (reg (stage r k) 1 + reg (stage r k) 2).msb := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202bf0
    (add_r64_r64_effect_step 0x202bed 0x48 0xd1 (by decide) rfl)
    (add_r64_r64_effect_exact 0x202bed 0x48 0xd1 (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  refine ⟨Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl),?_⟩
  have hf : flags t = (addSpec (reg (stage r k) 1) (reg (stage r k) 2)).2 := exactFlags e.flags
  rw [cc,(Fetched.result step o).next o]
  change condHolds 8 (flags t) = _
  rw [hf,condHolds_8]; rfl

private theorem andChecks (o : Ordinary r) (h : Reached r k root 0x202be8) :
    Retained r k root 0x202beb ∧ cc (stage r (k+1)) 5 =
      !(((reg (stage r k) 7).setWidth 8 &&& (reg (stage r k) 8).setWidth 8) == 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202beb
    (test_r8_r8_rex_effect_step 0x202be8 0x44 0xc7 (by decide) rfl)
    (test_r8_r8_rex_effect_exact 0x202be8 0x44 0xc7 (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have z : (flags t).ZF = (((reg (stage r k) 7).setWidth 8 &&&
      (reg (stage r k) 8).setWidth 8) == 0) := e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [cc,(Fetched.result step o).next o]
  change condHolds 5 (flags t) = _
  rw [condHolds_5,z]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret sp base delta : Word} {idx : Fin 128}

private theorem twoFlags (a b : Bool) :
    (!(((if a then 1#8 else 0#8) &&& (if b then 1#8 else 0#8)) == 0)) = (a && b) := by
  cases a <;> cases b <;> decide

structure SeekBranch (r : KernelRun) (k l : Nat) (root : Word) (result : Option Word) : Prop where
  dest : Reached r l root (if result.isSome then 0x202bf2 else 0x202b95)
  step : Still r k l
  keep : ∀ j, j ≠ 1 → j ≠ 7 → j ≠ 8 → reg (stage r l) j = reg (stage r k) j
  answer : ∀ v, result = some v → reg (stage r l) 1 = v

theorem sys_lseek_guard (o : Ordinary r) (h : Reached r k root 0x202bcd)
    (atBase : reg (stage r k) 1 = base) (inc : reg (stage r k) 2 = delta)
    (valid : 0 ≤ base.toInt) :
    ∃ l, SeekBranch r k l root (if seekOK base delta then some (base + delta) else none) := by
  obtain ⟨a,positive⟩ := positiveTest o h
  rw [inc] at positive
  have b : Changed r (k+1) root 0x202bd4 7
      (mergeGPR 8 (if decide (0 < delta.toInt) then 1#8 else 0#8) (reg (stage r (k+1)) 7)) :=
    setccRexStep o a.dest 15 0x40 0xc7 (by decide) rfl _ positive (by constructor; decide; decide; kernel_rfl)
  have c := movLimit o b.dest
  have d := xorLimit o c.dest
  obtain ⟨e,ef⟩ := cmp64RRStep o d.dest 0x4c 0xc1 (by decide) rfl
    (by constructor; decide; decide; kernel_rfl)
  have gt : cc (stage r (k+5)) 15 = decide ((seekLimit ^^^ delta).toInt < base.toInt) := by
    rw [cc,ef,cmpSpec_jg]
    change decide ((reg (stage r (k+4)) 8).toInt < (reg (stage r (k+4)) 1).toInt) = _
    rw [d.val,c.val,c.other 2 (by decide),b.other 2 (by decide),a.regs,inc,
      d.other 1 (by decide),c.other 1 (by decide),b.other 1 (by decide),a.regs,atBase]
  have f : Changed r (k+5) root 0x202be8 8
      (mergeGPR 8 (if decide ((seekLimit ^^^ delta).toInt < base.toInt) then 1#8 else 0#8)
        (reg (stage r (k+5)) 8)) :=
    setccRexStep o e.dest 15 0x41 0xc0 (by decide) rfl _ gt (by constructor; decide; decide; kernel_rfl)
  obtain ⟨g,flag⟩ := andChecks o f.dest
  rw [f.other 7 (by decide),e.regs,d.other 7 (by decide),c.other 7 (by decide),b.val,
    setWidth_mergeGPR8,f.val,setWidth_mergeGPR8,twoFlags] at flag
  have check : cc (stage r (k+7)) 5 = decide (overflow base delta) := by
    rw [flag,Bool.eq_iff_iff]; simp [overflow]
  have u := cond8 o g.dest 5 0xa8 _ check (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := ((((((a.still.trans b.still).trans c.still).trans d.still).trans e.still).trans
    f.still).trans g.still).trans u.still
  have keep (j : BitVec 5) (j7 : j ≠ 7) (j8 : j ≠ 8) :
      reg (stage r (k+8)) j = reg (stage r k) j := by
    rw [u.regs,g.regs,f.other j j8,e.regs,d.other j j8,c.other j j8,b.other j j7,a.regs]
  have crit := seek_guard base delta valid
  by_cases high : overflow base delta
  · rw [decide_eq_true high] at u
    rw [ite_eq_right (fun ok => (crit.mpr ok).1 high)]
    exact ⟨k+8,u.dest,st,fun j _ => keep j,by intro _ eq; cases eq⟩
  rw [decide_eq_false high] at u
  obtain ⟨v,sign⟩ := addSeek o u.dest
  rw [keep 1 (by decide) (by decide),atBase,keep 2 (by decide) (by decide),inc] at sign
  have w := cond8 o v.dest 8 0xa3 _ sign (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨k+10,?_,(st.trans v.still).trans w.still,?_,?_⟩
  · split
    · rename_i ok
      rw [(crit.mpr ok).2] at w
      exact w.dest
    · rename_i no
      have neg : (base+delta).msb = true := by
        cases s : (base+delta).msb
        · exact False.elim (no (crit.mp ⟨high,s⟩))
        · rfl
      rw [neg] at w
      exact w.dest
  · intro j j1 j7 j8
    rw [w.regs,v.other j j1,keep j j7 j8]
  · intro z eq
    split at eq
    · cases eq
      rw [w.regs,v.val,keep 1 (by decide) (by decide),keep 2 (by decide) (by decide),atBase,inc]
    · cases eq

def positionAddr (idx : Fin 128) := ofileAddr idx + 16
def filePosition (m : Ram) (idx : Fin 128) := memLoad m (positionAddr idx) 64

theorem position_val (idx : Fin 128) : (positionAddr idx).toNat = (ofileAddr idx).toNat + 16 :=
  Pipes.small_add (a:=ofileAddr idx) (i:=16) (by have := ofileAddr_bounds idx; omega)

theorem sys_lseek_commit (o : Ordinary r) (h : Reached r k root 0x202bf2)
    (live : LiveTables (r.state k).cpu.external) (file : reg (stage r k) 6 = ofileAddr idx) :
    Reached r (k+2) root 0x202bf9 ∧ reg (stage r (k+2)) 0 = reg (stage r k) 1 ∧
    filePosition (r.state (k+2)).cpu.external idx = reg (stage r k) 1 ∧
    (∀ j, j ≠ 0 → reg (stage r (k+2)) j = reg (stage r k) j) ∧
    Flow r k (k+2) (RangeMask (positionAddr idx) 8) := by
  have ib := ofileAddr_bounds idx
  have loc := position_val idx
  obtain ⟨a,regs,flow,after⟩ := Dispatch.store64Step o h 0x48 (by decide) 1 (.base 6 (.d8 16))
    (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (a:=positionAddr idx) (P:=RangeMask (positionAddr idx) 8)
    (by change reg (stage r k) 6 + 16 = _; rw [file]; rfl)
    (live.writable (by omega) (by omega)) (by omega)
    (by intro j hj; have := Pipes.small_add (a:=positionAddr idx) (i:=j) (by omega); exact ⟨by omega,by omega⟩)
  have b : Changed r (k+1) root 0x202bf9 0 (reg (stage r (k+1)) 1) :=
    mov64RRStep o a 0x48 0xc8 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  exact ⟨b.dest,b.val.trans (regs 1),
    (stillMemLoadEq b.still (positionAddr idx) 64 (by omega)).trans
      (memLoad_after_store_self after (by omega) (by decide) (by decide)),
    fun j j0 => (b.other j j0).trans (regs j),flow.trans (.plain b.still)⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret sp base delta whence : Word}
  {idx : Fin 128} {slot : Fin 16} {fd : Fin 32} {i : Slot}

private theorem markDi (o : Ordinary r) (h : Reached r k root 0x202b67) :
    Changed r k root 0x202b6a 7 (mergeGPR 8 1 (reg (stage r k) 7)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x202b6a
    (mov_r8_imm8_rex_effect_step 0x202b67 0x40 (by decide) 0xb7 (by decide) 1)
    (mov_r8_imm8_rex_effect_exact 0x202b67 0x40 (by decide) 0xb7 (by decide) 1)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 7,.rip]; simp; exact ne) rfl

private theorem checkDi (o : Ordinary r) (h : Reached r k root 0x202b6c)
    (val : (reg (stage r k) 7).setWidth 8 = 1) :
    Retained r k root 0x202b6f ∧ cc (stage r (k+1)) 4 = false := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202b6f
    (test_r8_r8_rex_effect_step 0x202b6c 0x40 0xff (by decide) rfl)
    (test_r8_r8_rex_effect_exact 0x202b6c 0x40 0xff (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have z : (flags t).ZF = (((reg (stage r k) 7).setWidth 8 &&& (reg (stage r k) 7).setWidth 8) == 0) :=
    e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 4 = _
  rw [cc,condHolds_4,z,val]; rfl

theorem sys_lseek_lookup (o : Ordinary r) (h : Reached r k root 0x202b30)
    (live : LiveTables (r.state k).cpu.external)
    (handle : fdOfile (r.state k).cpu.external slot fd = idx.val+1)
    (proc : reg (stage r k) 7 = Roles.procAddr slot) (arg : reg (stage r k) 6 = num fd.val) :
    Reached r (k+14) root 0x202b71 ∧ Still r k (k+14) ∧ reg (stage r (k+14)) 6 = ofileAddr idx ∧
    (∀ j, j ≠ 0 → j ≠ 6 → j ≠ 7 → reg (stage r (k+14)) j = reg (stage r k) j) := by
  have pre : Changed r k root 0x202b37 0 0xfffffffffffffff7 :=
    Trap.mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xfffffff7 (by constructor; decide; decide; kernel_rfl)
  obtain ⟨a,fl⟩ := compareFd o pre.dest (by constructor; decide; decide; kernel_rfl)
  have sm : cc (stage r (k+2)) 7 = false := by
    rw [cc,fl,pre.other 6 (by decide),arg,cmpSpec_ja]
    have hf := fd.isLt
    rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by change ¬ 31 < fd.val; omega)
  have b := cond8 o a.dest 7 0x14 false sm (by constructor; decide; decide; kernel_rfl) (by decide)
  have bounds := fdAddr_bounds slot fd
  have front := (pre.still.trans a.still).trans b.still
  have c := movzwlStep o b.dest 6 (.sib 7 (some 6) 2 (.d32 0x308)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl) (a:=fdAddr slot fd)
    (by change reg (stage r (k+3)) 7 + (reg (stage r (k+3)) 6 <<< 2) + 0x308 = _
        rw [b.regs,a.regs,pre.other 7 (by decide),proc,b.regs,a.regs,pre.other 6 (by decide),arg,fd_sib_addr])
    ((live.flow (P:=fun _ => False) (.plain front)).backed (by omega) (by omega))
  have ord : reg (stage r (k+4)) 6 = num (idx.val+1) := c.val.trans (by
    rw [stillMemLoadEq front _ _ (by omega),fdNumber handle])
  have f : Changed r (k+4) root 0x202b4b 7
      ((leaSpec 32 (reg (stage r (k+4)) 6 + (0xffffff7f#32).signExtend 64)).setWidth 64) :=
    lea32Step o c.dest 7 (.base 6 (.d32 0xffffff7f)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
  obtain ⟨g,test⟩ := cmp16Imm8Step o f.dest 0xff 0x80 rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨valid,dec,_⟩ := validMark idx
  have inRange : cc (stage r (k+6)) 3 = true := by
    rw [cc,test]
    change condHolds 3 (cmpSpec ((reg (stage r (k+5)) 7).setWidth 16) 0xff80) = _
    rw [f.val,ord]; exact valid
  have z := cond8 o g.dest 3 8 true inRange (by constructor; decide; decide; kernel_rfl) (by decide)
  have u := decIndex o z.dest (by constructor; decide; decide; kernel_rfl)
  have index : reg (stage r (k+8)) 6 = num idx.val := by
    rw [u.val,lo,z.regs,g.regs,f.other 6 (by decide),ord,dec]
  have v := triple o u.dest (by constructor; decide; decide; kernel_rfl)
  have w : Changed r (k+9) root 0x202b67 6 ((reg (stage r (k+9)) 0 <<< 3)+0x211d60) :=
    lea64Step o v.dest 0x48 (by decide) 6 (.abs (some 0) 3 0x211d60) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
  have y := markDi o w.dest
  have e : Changed r (k+11) root 0x202b6c 0 0 :=
    xor32SelfStep o y.dest 0xc0 rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨d,flag⟩ := checkDi o e.dest (by rw [e.other 7 (by decide),y.val,setWidth_mergeGPR8])
  have jmp := cond8 o d.dest 4 0xe7 false flag (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨jmp.dest,front.trans ((c.still.trans f.still).trans ((g.still.trans z.still).trans
    ((u.still.trans v.still).trans (w.still.trans (y.still.trans
    (e.still.trans (d.still.trans jmp.still))))))),?_,?_⟩
  · rw [jmp.regs,d.regs,e.other 6 (by decide),y.other 6 (by decide),w.val,v.val,index,ofile_index_addr]
  · intro j n0 n6 n7
    rw [jmp.regs,d.regs,e.other j n0,y.other j n7,w.other j n6,v.other j n0,u.other j n6,
      z.regs,g.regs,f.other j n7,c.other j n6,b.regs,a.regs,pre.other j n0]

private theorem seekDirTest (o : Ordinary r) (h : Reached r k root 0x202b90) :
    Changed r k root 0x202b93 1 (reg (stage r k) 1 ||| reg (stage r k) 2) ∧
    cc (stage r (k+1)) 4 = decide (reg (stage r k) 1 = 0 ∧ reg (stage r k) 2 = 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202b93
    (or_r64_r64_effect_step 0x202b90 0x48 0xd1 (by decide) rfl)
    (or_r64_r64_effect_exact 0x202b90 0x48 0xd1 (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  refine ⟨Fetched.change step o e.writes (fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl),?_⟩
  have zero : (flags t).ZF = ((reg (stage r k) 1 ||| reg (stage r k) 2) == 0) := e.flags.2.2.2.1
  rw [(Fetched.result step o).next o]
  change cc t 4 = _
  rw [cc,condHolds_4,zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  exact BitVec.or_eq_zero_iff

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret sp base delta whence : Word}
  {idx : Fin 128} {slot : Fin 16} {fd : Fin 32} {i : Slot} {m : Ram}

def invalidSeek : Word := 0xffffffffffffffea
def pipeSeek : Word := 0xffffffffffffffe3

def seekFrom (base delta : Word) : Option Word :=
  if seekOK base delta then some (base+delta) else none

def seekFile (cur size delta whence : Word) : Option Word :=
  if whence = 0 then seekFrom 0 delta
  else if whence = 2 then seekFrom size delta
  else if whence = 1 then seekFrom cur delta
  else none

def seekTarget (kind : BitVec 32) (cur size delta whence : Word) : Option Word :=
  if kind = 1 then seekFile cur size delta whence
  else if kind = 2 ∧ whence = 0 ∧ delta = 0 then some 0
  else none

def seekError (kind : BitVec 32) : Word := if kind = 1 ∨ kind = 2 then invalidSeek else pipeSeek

private def SeekKeep (r : KernelRun) (k l : Nat) : Prop :=
  ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 7 → j ≠ 8 → reg (stage r l) j = reg (stage r k) j

private structure Routed (r : KernelRun) (k l : Nat) (root : Word) (target : Option Word)
    (err : Word) : Prop where
  step : Still r k l
  keep : SeekKeep r k l
  dest : Reached r l root (if target.isSome then 0x202bf2 else 0x202b95)
  fail : target = none → reg (stage r l) 0 = err
  ok : ∀ v, target = some v → reg (stage r l) 1 = v

private theorem Routed.before {err : Word} {target : Option Word}
    (res : Routed r l t root target err) (step : Still r k l) (keep : SeekKeep r k l) :
    Routed r k t root target err :=
  ⟨step.trans res.step,fun j h0 h1 h7 h8 => (res.keep j h0 h1 h7 h8).trans (keep j h0 h1 h7 h8),
    res.dest,res.fail,res.ok⟩

private theorem routeAdd (o : Ordinary r) (h : Reached r l root 0x202bcd)
    (st : Still r k l) (keep : SeekKeep r k l)
    (ax : reg (stage r l) 0 = invalidSeek)
    (atBase : reg (stage r l) 1 = base) (inc : reg (stage r k) 2 = delta)
    (valid : 0 ≤ base.toInt) :
    ∃ t, Routed r k t root (seekFrom base delta) invalidSeek := by
  obtain ⟨t,res⟩ := sys_lseek_guard o h atBase
    ((keep 2 (by decide) (by decide) (by decide) (by decide)).trans inc) valid
  exact ⟨t, Routed.before ⟨res.step,fun j _ => res.keep j,res.dest,
    fun _ => (res.keep 0 (by decide) (by decide) (by decide)).trans ax,res.answer⟩ st keep⟩

private theorem routeLoad (o : Ordinary r) (h : Reached r l root 0x202bca)
    (st : Still r k l) (keep : SeekKeep r k l) (ax : reg (stage r l) 0 = invalidSeek)
    (a : Word) (ptr : reg (stage r l) 1 = a) (inc : reg (stage r k) 2 = delta)
    (rd : Backed (r.state l).cpu.external a 8)
    (valid : 0 ≤ (memLoad (r.state k).cpu.external a 64).toInt) (bd : a.toNat+8 ≤ 0x1600000) :
    ∃ t, Routed r k t root (seekFrom (memLoad (r.state k).cpu.external a 64) delta) invalidSeek := by
  have load : Changed r l root 0x202bcd 1 (memLoad (r.state l).cpu.external a 64) :=
    Dispatch.load64Step o h 0x48 (by decide) 1 (.base 1 .none) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r l) 1 + 0 = _; rw [ptr]; simp) rd
  exact routeAdd o load.dest (st.trans load.still)
    (fun j h0 h1 h7 h8 => (load.other j h1).trans (keep j h0 h1 h7 h8))
    ((load.other 0 (by decide)).trans ax) (load.val.trans (stillMemLoadEq st _ _ bd)) inc valid

private theorem routeFile (o : Ordinary r) (h : Reached r k root 0x202b97)
    (file : reg (stage r k) 6 = ofileAddr idx)
    (inc : reg (stage r k) 2 = delta) (mode0 : reg (stage r k) 1 = whence)
    (tables : LiveTables (r.state k).cpu.external) (live : Resident (r.state k).cpu.external)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (curOk : 0 ≤ (filePosition (r.state k).cpu.external idx).toInt)
    (endOk : 0 ≤ (sizeWord (r.state k).cpu.external i).toInt) :
    ∃ t, Routed r k t root (seekFile (filePosition (r.state k).cpu.external idx)
      (sizeWord (r.state k).cpu.external i) delta whence) invalidSeek := by
  have a : Changed r k root 0x202b9e 0 invalidSeek :=
    Trap.mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xffffffea (by constructor; decide; decide; kernel_rfl)
  obtain ⟨b,bz,_⟩ := test64SelfStep o a.dest 0x48 0xc9 (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  change cc _ 4 = decide (reg (stage r (k+1)) 1 = 0) at bz
  rw [a.other 1 (by decide),mode0] at bz
  have c := cond8 o b.dest 4 0x2a _ bz (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := (a.still.trans b.still).trans c.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) : reg (stage r (k+3)) j = reg (stage r k) j := by
    rw [c.regs,b.regs,a.other j j0]
  have ax : reg (stage r (k+3)) 0 = invalidSeek := by rw [c.regs,b.regs,a.val]
  have cx := (keep 1 (by decide)).trans mode0
  unfold seekFile
  split
  · rename_i set
    rw [decide_eq_true set] at c
    exact routeAdd o c.dest st (fun j h0 _ _ _ => keep j h0) ax (cx.trans set) inc (by decide)
  rename_i ns
  rw [decide_eq_false ns] at c
  obtain ⟨d,df⟩ := Dispatch.cmp64Imm8Step o c.dest 0x48 0xf9 2 (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have dz : cc (stage r (k+4)) 4 = (whence == 2) := by
    rw [cc,df,condHolds_4,cmpSpec_ZF]
    change (reg (stage r (k+3)) 1 == 2) = _
    rw [cx]
  have e := cond8 o d.dest 4 0x10 _ dz (by constructor; decide; decide; kernel_rfl) (by decide)
  have st5 := (st.trans d.still).trans e.still
  have k5 := fun j => (e.regs j).trans (d.regs j)
  have ax5 := (k5 0).trans ax
  have di := ofileAddr_bounds idx
  split
  · rename_i atEnd
    rw [beq_iff_eq.mpr atEnd] at e
    have z8 := ofile8_toNat idx
    have f : Changed r (k+5) root 0x202bbc 1
        (num (ramReadU32 (r.state (k+5)).cpu.external (ofileAddr idx+8)).toNat) :=
      Dispatch.load32LowStep o e.dest 1 (.base 6 (.d8 8)) (by decide) rfl rfl
        (by constructor; decide; decide; kernel_rfl)
        (by change reg (stage r (k+5)) 6 + 8 = _; rw [k5,keep 6 (by decide),file])
        ((tables.flow (P:=StackPart 0) (.plain st5)).backed (by omega) (by omega))
    have ib := i.isLt
    have index : reg (stage r (k+6)) 1 = num i.val := by
      unfold ofileIdx at which
      rw [f.val,num_word_eq_memLoad32,stillMemLoadEq st5 _ _ (by omega),which,ofNat32_setWidth64 (by omega)]
    have g : Changed r (k+6) root 0x202bc3 1
        (BitVec.ofInt 64 ((reg (stage r (k+6)) 1).toInt * ((0x2068#32).signExtend 64).toInt)) :=
      imul64Imm32Step o f.dest 0x48 0xc9 (by decide) rfl 8296 (by constructor; decide; decide; kernel_rfl)
    have u : Changed r (k+7) root 0x202bca 1 (reg (stage r (k+7)) 1 + num 0x222ae8) :=
      lea64Step o g.dest 0x48 (by decide) 1 (.base 1 (.d32 0x222ae8)) (by decide) rfl rfl
        (by constructor; decide; decide; kernel_rfl)
    have st8 := ((st5.trans f.still).trans g.still).trans u.still
    have loc := inodeAt_val i
    have iz : (inodeAt i+8).toNat = (inodeAt i).toNat+8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
    refine routeLoad o u.dest st8 ?_ ?_ (inodeAt i+8) ?_ inc
      ((live.flow (P:=StackPart 0) (.plain st8)).backed (by omega) (by omega)) endOk (by omega)
    · intro j j0 j1 _ _
      rw [u.other j j1,g.other j j1,f.other j j1,k5,keep j j0]
    · rw [u.other 0 (by decide),g.other 0 (by decide),f.other 0 (by decide),ax5]
    · rw [u.val,g.val,index,inode_imul_stride]
      change _ = inodeAt i + num 8
      rw [inodeAt,num_add,num_add]; exact congrArg num (by omega)
  rename_i ne
  rw [beq_eq_false_iff_ne.mpr ne] at e
  obtain ⟨f,ff⟩ := Dispatch.cmp64Imm8Step o e.dest 0x48 0xf9 1 (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl)
  have fz : cc (stage r (k+6)) 5 = !(whence == 1) := by
    rw [cc,ff,condHolds_5,cmpSpec_ZF]
    change (!(reg (stage r (k+5)) 1 == 1)) = _
    rw [k5,cx]
  have g := cond8 o f.dest 5 0xe6 _ fz (by constructor; decide; decide; kernel_rfl) (by decide)
  have st7 := (st5.trans f.still).trans g.still
  have k7 := fun j => (g.regs j).trans ((f.regs j).trans (k5 j))
  split
  · rename_i cur
    rw [beq_iff_eq.mpr cur] at g
    have u : Changed r (k+7) root 0x202bb3 1 (reg (stage r (k+7)) 6 + 16) :=
      lea64Step o g.dest 0x48 (by decide) 1 (.base 6 (.d8 16)) (by decide) rfl rfl
        (by constructor; decide; decide; kernel_rfl)
    have v := jump8 o u.dest 0x15 (by constructor; decide; decide; kernel_rfl) (by decide)
    have st9 := (st7.trans u.still).trans v.still
    have loc := position_val idx
    refine routeLoad o v.dest st9 ?_ ?_ (positionAddr idx) ?_ inc
      ((tables.flow (P:=StackPart 0) (.plain st9)).backed (by omega) (by omega)) curOk (by omega)
    · intro j j0 j1 _ _
      rw [v.regs,u.other j j1,k7,keep j j0]
    · rw [v.regs,u.other 0 (by decide),k7,ax]
    · rw [v.regs,u.val,k7,keep 6 (by decide),file]; rfl
  · rename_i bad
    rw [beq_eq_false_iff_ne.mpr bad] at g
    exact ⟨k+7,st7,fun j j0 _ _ _ => (k7 j).trans (keep j j0),g.dest,
      fun _ => (k7 0).trans ax,by intro _ eq; cases eq⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret sp base delta whence : Word}
  {idx : Fin 128} {slot : Fin 16} {fd : Fin 32} {i : Slot} {m : Ram}

def seekResult (m : Ram) (idx : Fin 128) (i : Slot) (delta whence : Word) : Option Word :=
  seekTarget (ofileKind m idx) (filePosition m idx) (sizeWord m i) delta whence

def ValidSeekFile (m : Ram) (idx : Fin 128) (i : Slot) : Prop :=
  ofileKind m idx = 1 →
    ofileIdx m idx = BitVec.ofNat 32 i.val ∧ 0 ≤ (filePosition m idx).toInt ∧ 0 ≤ (sizeWord m i).toInt

private theorem seekRoute (o : Ordinary r) (h : Reached r l root 0x202b75)
    (flow : Flow r k l (StackPart sp))
    (file : reg (stage r l) 6 = ofileAddr idx)
    (inc : reg (stage r l) 2 = delta) (mode0 : reg (stage r l) 1 = whence)
    (tables : LiveTables (r.state k).cpu.external) (live : Resident (r.state k).cpu.external)
    (valid : ValidSeekFile (r.state k).cpu.external idx i) :
    ∃ t, Routed r l t root (seekResult (r.state k).cpu.external idx i delta whence)
      (seekError (ofileKind (r.state k).cpu.external idx)) := by
  have ib := ofileAddr_bounds idx
  have v4 := ofile4_toNat idx
  have a : Changed r l root 0x202b78 7
      (num (ramReadU32 (r.state l).cpu.external (ofileAddr idx+4)).toNat) :=
    Dispatch.load32LowStep o h 7 (.base 6 (.d8 4)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r l) 6 + 4 = _; rw [file])
      ((tables.flow flow).backed (by omega) (by omega))
  have kind : lo (stage r (l+1)) 7 = ofileKind (r.state k).cpu.external idx := by
    rw [lo,a.val,num_word_eq_memLoad32,lo_of_setWidth64,stackLoad flow _ _ (by omega)]; rfl
  obtain ⟨b,bf⟩ := cmpKind o a.dest 0xff 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have bz : cc (stage r (l+2)) 4 = (ofileKind (r.state k).cpu.external idx == 1) := by
    rw [cc,bf,condHolds_4,cmpSpec_ZF]
    change (lo (stage r (l+1)) 7 == 1) = _
    rw [kind]
  have c := cond8 o b.dest 4 0x1a _ bz (by constructor; decide; decide; kernel_rfl) (by decide)
  have first := (a.still.trans b.still).trans c.still
  have keep (j : BitVec 5) (j7 : j ≠ 7) : reg (stage r (l+3)) j = reg (stage r l) j := by
    rw [c.regs,b.regs,a.other j j7]
  unfold seekResult seekTarget seekError
  by_cases one : ofileKind (r.state k).cpu.external idx = 1
  · rw [beq_iff_eq.mpr one] at c
    rw [ite_eq_left one,ite_eq_left (Or.inl one)]
    obtain ⟨inode,cur,sz⟩ := valid one
    have full := flow.trans (.plain first)
    have v8 := ofile8_toNat idx
    have loc := position_val idx
    have whereAt := inodeAt_val i
    have := i.isLt
    have iz : (inodeAt i+8).toNat = (inodeAt i).toNat+8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
    have fileEq : ofileIdx (r.state (l+3)).cpu.external idx = ofileIdx (r.state k).cpu.external idx :=
      stackLoad full _ _ (by omega)
    have curEq : filePosition (r.state (l+3)).cpu.external idx = filePosition (r.state k).cpu.external idx :=
      stackLoad full _ _ (by omega)
    have endEq : sizeWord (r.state (l+3)).cpu.external i = sizeWord (r.state k).cpu.external i :=
      stackLoad full _ _ (by omega)
    obtain ⟨t,res⟩ := routeFile o c.dest ((keep 6 (by decide)).trans file)
      ((keep 2 (by decide)).trans inc) ((keep 1 (by decide)).trans mode0)
      (tables.flow full) (live.flow full) (fileEq.trans inode) (by rw [curEq]; exact cur)
      (by rw [endEq]; exact sz)
    rw [curEq,endEq] at res
    exact ⟨t,res.before first (fun j _ _ j7 _ => keep j j7)⟩
  rw [beq_eq_false_iff_ne.mpr one] at c
  rw [ite_eq_right one]
  have d : Changed r (l+3) root 0x202b84 0 pipeSeek :=
    Trap.mov64Imm32Step o c.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffe3
      (by constructor; decide; decide; kernel_rfl)
  obtain ⟨e,ef⟩ := cmpKind o d.dest 0xff 2 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have ez : cc (stage r (l+5)) 5 = !(ofileKind (r.state k).cpu.external idx == 2) := by
    rw [cc,ef,condHolds_5,cmpSpec_ZF]
    change (!(lo (stage r (l+4)) 7 == 2)) = _
    unfold lo at kind ⊢
    rw [d.other 7 (by decide),c.regs,b.regs,kind]
  have f := cond8 o e.dest 5 0x0c _ ez (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := ((first.trans d.still).trans e.still).trans f.still
  have k6 (j : BitVec 5) (j0 : j ≠ 0) (j7 : j ≠ 7) : reg (stage r (l+6)) j = reg (stage r l) j := by
    rw [f.regs,e.regs,d.other j j0,keep j j7]
  by_cases two : ofileKind (r.state k).cpu.external idx = 2
  · rw [beq_iff_eq.mpr two] at f
    rw [ite_eq_left (Or.inr two)]
    have g : Changed r (l+6) root 0x202b90 0 invalidSeek :=
      Trap.mov64Imm32Step o f.dest 0x48 0xc0 (by decide) rfl rfl 0xffffffea
        (by constructor; decide; decide; kernel_rfl)
    obtain ⟨u,uz⟩ := seekDirTest o g.dest
    rw [g.other 1 (by decide),g.other 2 (by decide),k6 1 (by decide) (by decide),
      k6 2 (by decide) (by decide),mode0,inc] at uz
    have v := cond8 o u.dest 4 0x20 _ uz (by constructor; decide; decide; kernel_rfl) (by decide)
    have st9 := ((st.trans g.still).trans u.still).trans v.still
    have k9 (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j7 : j ≠ 7) :
        reg (stage r (l+9)) j = reg (stage r l) j := by
      rw [v.regs,u.other j j1,g.other j j0,k6 j j0 j7]
    by_cases reset : whence = 0 ∧ delta = 0
    · rw [decide_eq_true reset] at v
      rw [ite_eq_left (And.intro two reset)]
      have w : Changed r (l+9) root 0x202bb7 1 0 :=
        xor32SelfStep o v.dest 0xc9 rfl rfl (by constructor; decide; decide; kernel_rfl)
      have x := jump8 o w.dest 0x39 (by constructor; decide; decide; kernel_rfl) (by decide)
      refine ⟨l+11,(st9.trans w.still).trans x.still,?_,x.dest,?_,?_⟩
      · intro j j0 j1 j7 _
        rw [x.regs,w.other j j1,k9 j j0 j1 j7]
      · intro eq; cases eq
      · intro z eq; cases eq; rw [x.regs,w.val]
    · rw [decide_eq_false reset] at v
      rw [ite_eq_right (fun bad => reset bad.2)]
      exact ⟨l+9,st9,fun j j0 j1 j7 _ => k9 j j0 j1 j7,v.dest,
        fun _ => (v.regs 0).trans ((u.other 0 (by decide)).trans g.val),by intro _ eq; cases eq⟩
  · rw [beq_eq_false_iff_ne.mpr two] at f
    rw [ite_eq_right (fun bad => two bad.1),ite_eq_right (fun bad => bad.elim one two)]
    exact ⟨l+6,st,fun j j0 _ j7 _ => k6 j j0 j7,f.dest,
      fun _ => (f.regs 0).trans ((e.regs 0).trans d.val),by intro _ eq; cases eq⟩
end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret sp base delta whence : Word}
  {idx : Fin 128} {slot : Fin 16} {fd : Fin 32} {i : Slot} {m : Ram}

def SeekMask (sp : Word) (idx : Fin 128) (target : Option Word) (x : Word) : Prop :=
  StackPart sp x ∨ target.isSome = true ∧ RangeMask (positionAddr idx) 8 x

private theorem seekPop (o : Ordinary r) (success : Bool)
    (h : Reached r l root (if success then 0x202bf9 else 0x202b95))
    (low : ret.toNat < 2^32)
    (stk : Words (r.state l).cpu.external (reg (stage r l) 4) [reg (stage r k) 5,ret])
    (pos : reg (stage r l) 4 = reg (stage r k) 4 - 8)
    (keep : ∀ j, callee j → j ≠ 4 → j ≠ 5 → reg (stage r l) j = reg (stage r k) j) :
    Unwound r k l (l+2) root ret (reg (stage r l) 0) := by
  have a : Popped r l root ((if success then 0x202bf9 else 0x202b95)+1) (reg (stage r l) 4) 5
      (reg (stage r k) 5) :=
    pop o h rfl stk.first 0x5d (by unfold PopOpcode; decide) (by decide)
      (by cases success <;> (constructor; decide; decide; kernel_rfl))
  have b := leave o a.dest a.ptr (stk.rest.first.move a.below) low
    (by cases success <;> (constructor; decide; decide; kernel_rfl))
  refine ⟨a.still.trans b.still,b.dest,?_,?_,?_⟩
  · rw [b.val,pos,BitVec.sub_add_cancel]
  · rw [b.other 0 (by decide),a.regs 0 (by decide) (by decide)]
  · intro j cj j4
    rw [b.other j j4]
    by_cases j5 : j = 5
    · subst j; exact a.val
    rw [a.regs j j5 j4,keep j cj j4 j5]

theorem sys_lseek (o : Ordinary r) (h : Entering r k root 0x202b30 ret 1)
    (live : Resident (r.state k).cpu.external) (tables : LiveTables (r.state k).cpu.external)
    (handle : fdOfile (r.state k).cpu.external slot fd = idx.val+1)
    (proc : reg (stage r k) 7 = Roles.procAddr slot) (arg : reg (stage r k) 6 = num fd.val)
    (inc : reg (stage r k) 2 = delta) (mode0 : reg (stage r k) 1 = whence)
    (valid : ValidSeekFile (r.state k).cpu.external idx i) :
    let m := (r.state k).cpu.external
    let target := seekResult m idx i delta whence
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4)
      (target.getD (seekError (ofileKind m idx))) (SeekMask (reg (stage r k) 4) idx target) ∧
      filePosition (r.state t).cpu.external idx = target.getD (filePosition m idx) := by
  obtain ⟨hit,pre,file,regs⟩ := sys_lseek_lookup o h.dest tables handle proc arg
  have rsp := regs 4 (by decide) (by decide) (by decide)
  have stack := h.stack.still pre rsp
  have a := push o hit rfl stack.free.fst 0x55 (by unfold PushOpcode; decide)
    (by constructor; decide; decide; kernel_rfl)
  have front := (Flow.plain pre).trans (pushFlow a (Nat.le_of_eq (congrArg BitVec.toNat rsp)))
  have b : Changed r (k+15) root 0x202b75 5 (reg (stage r (k+15)) 4) :=
    mov64RRStep o a.dest 0x48 0xe5 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have flow := front.trans (.plain b.still)
  obtain ⟨l,res⟩ := seekRoute o b.dest flow
    ((b.other 6 (by decide)).trans ((a.regs 6 (by decide)).trans file))
    (by rw [b.other 2 (by decide),a.regs 2 (by decide),regs 2 (by decide) (by decide) (by decide),inc])
    (by rw [b.other 1 (by decide),a.regs 1 (by decide),regs 1 (by decide) (by decide) (by decide),mode0])
    tables live valid
  have all := flow.trans (.plain res.step)
  have sp0 := res.keep 4 (by decide) (by decide) (by decide) (by decide)
  have atPtr := (res.keep 6 (by decide) (by decide) (by decide) (by decide)).trans
    ((b.other 6 (by decide)).trans ((a.regs 6 (by decide)).trans file))
  have pos : reg (stage r l) 4 = reg (stage r k) 4 - 8 := by
    rw [sp0,b.other 4 (by decide),a.ptr,rsp]
  have ws := ((stack.push a).still (b.still.trans res.step)
    (sp0.trans (b.other 4 (by decide)))).words
  change Words _ _ [reg (stage r (k+14)) 5,ret] at ws
  rw [regs 5 (by decide) (by decide) (by decide)] at ws
  have keep (j : BitVec 5) (cj : callee j) (j4 : j ≠ 4) (j5 : j ≠ 5) :
      reg (stage r l) j = reg (stage r k) j := by
    have js : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 8 := by
      rw [callee_saved_mem] at cj
      rcases cj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    rw [res.keep j js.1 js.2.1 js.2.2.2.1 js.2.2.2.2,b.other j j5,a.regs j j4,
      regs j js.1 js.2.2.1 js.2.2.2.1]
  have loc := position_val idx
  have bd := ofileAddr_bounds idx
  dsimp only
  cases goal : seekResult (r.state k).cpu.external idx i delta whence with
  | none =>
    have dest := res.dest
    rw [goal] at dest
    have done := seekPop o false dest h.low ws pos keep
    have result := all.trans (.plain done.steps)
    exact ⟨l+2,⟨done.dest,done.ptr,done.answer.trans (res.fail goal),done.saved,
      result.allow (fun _ hx => .inl hx)⟩,stackLoad result _ _ (by omega)⟩
  | some value =>
    have dest := res.dest
    rw [goal] at dest
    obtain ⟨after,ax,off,regs2,write⟩ := sys_lseek_commit o dest (tables.flow all) atPtr
    have ptr := regs2 4 (by decide)
    have above : Pipes.Above (r.state (l+2)).cpu.external (r.state l).cpu.external (reg (stage r l) 4) := by
      intro x lo hi
      apply write.frame _ (.inl hi)
      intro hit
      have := ws.first.lo
      unfold RangeMask at hit
      omega
    have done := seekPop o true after h.low (ws.survive ⟨above,ptr⟩) (ptr.trans pos)
      (fun j cj j4 j5 => (regs2 j (by rintro rfl; exact (by decide : ¬callee 0) cj)).trans (keep j cj j4 j5))
    have answer := res.ok value goal
    refine ⟨l+4,⟨done.dest,done.ptr,done.answer.trans (ax.trans answer),done.saved,?_⟩,?_⟩
    · exact ((all.allow fun _ hx => Or.inl hx).trans (write.allow fun _ hx => Or.inr ⟨rfl,hx⟩)).trans
        (.plain done.steps)
    · exact (stillMemLoadEq done.steps (positionAddr idx) 64 (by omega)).trans (off.trans answer)

end Ramfs

namespace Ramfs
open _root_.JobChannel.HTTPS.Agent.Low.Transfer
variable {r : KernelRun} {k n : Nat} {root : Word}
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
variable {ret sp : Word} {d : Harness.Pipe} {asked : Word}
private structure FileProbe (r : KernelRun) (l u : Nat) (root sp : Word) : Prop
    extends Pipes.Back r l u root 0x2026ab sp where
  over : Over r l u
  high : Held r l u
  cells : ∀ a, Cell (r.state l).cpu.external a → Cell (r.state u).cpu.external a
private theorem fileProbeReturn (o : Ordinary r)
    (h : AtCall r k root 0x205890 0x2026ab sp (Roles.procAddr who) buf (num n) 1)
    (space : Cell (r.state k).cpu.external (sp-8))
    (row : Row who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax) :
    FileProbe r k (k+checkCost buf n) root sp ∧ reg (stage r (k+checkCost buf n)) 0 = 0 := by
  obtain ⟨back,zero,fl⟩ := Transfer.uaccess_ok_base (write := true) o h (by decide)
    space row sparse span pos cap
  exact ⟨⟨back,Transfer.stackStatic fl,Transfer.stackHigh fl
    (by have := h.cell.hi; omega),fun _ => fl.cell⟩,zero⟩

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l : Nat} {root ret buf asked : Word} {slot : Fin 16}
  {idx : Fin 128} {fd : Fin 32} {i : Slot} {live : Present}

structure ReadInput (r : KernelRun) (k l : Nat) (root ret : Word) (slot : Fin 16)
    (idx : Fin 128) (buf : Word) (n : Nat) : Prop where
  dest : Reached r l root 0x2026ba
  stack : Returning r k l false ret
  over : Pipes.Over r k l
  high : Held r k l
  room : Space (r.state l).cpu.external (reg (stage r l) 4) 12
  count : reg (stage r l) 3 = num n
  ptr : reg (stage r l) 12 = ofileAddr idx
  address : reg (stage r l) 14 = buf
  proc : reg (stage r l) 15 = Roles.procAddr slot

theorem sys_read_input (o : Ordinary r)
    (s : FileEntry r k root ret false 12 slot fd idx buf asked)
    (ok : flagsWord (r.state k).cpu.external idx &&& 3 ≠ 1) (pos : 0 < amount asked)
    (ctx : Transfer.CopyContext r k root slot live buf (amount asked)) :
    ReadInput r k (k+38+Transfer.checkCost buf (amount asked)+4) root ret slot idx buf (amount asked) := by
  have a := fileReadCall (depth:=11) o s ok
  obtain ⟨back,zero⟩ := fileProbeReturn (buf:=buf) (n:=amount asked) o a.seen a.room.fst
    ((ctx.words.move a.over.frame).toRow) (Transfer.keptTables a.high.ram ctx.sparse)
    ctx.span pos (amount_bound asked)
  have res := afterCheck false o back.dest
  rw [ite_eq_left zero] at res
  have mem := fun x (c : Cell (r.state (k+38)).cpu.external x) => (back.cells x c).transport res.still.frame
  refine ⟨res.dest,checkRestore (a.resume _ back.toBack) res,(a.over.trans back.over).trans (.plain res.still),
    res.still.high.trans (back.high.trans a.high),?_,?_,?_,?_,?_⟩
  · rw [res.regs 4 (by decide),back.ptr,BitVec.sub_add_cancel]
    exact ⟨mem _ a.seen.cell,a.room.move mem⟩
  · rw [res.regs 3 (by decide),back.keep 3 (by decide) (by decide),a.count]
  · rw [res.regs 12 (by decide),back.keep 12 (by decide) (by decide)]
    exact a.ptr
  · rw [res.regs 14 (by decide),back.keep 14 (by decide) (by decide)]
    exact a.dest rfl
  · rw [res.regs 15 (by decide),back.keep 15 (by decide) (by decide)]
    exact a.process rfl

structure ReadCall (r : KernelRun) (k l : Nat) (root ret : Word) (slot : Fin 16)
    (idx : Fin 128) (i : Slot) (buf : Word) (n : Nat) : Prop where
  entry : Entering r l root 0x203380 0x2026d1 7
  over : Pipes.Over r k l
  high : Held r k l
  ino : lo (stage r l) 7 = BitVec.ofNat 32 i.val
  offset : reg (stage r l) 6 = filePosition (r.state k).cpu.external idx
  target : reg (stage r l) 2 = 0x629980
  count : reg (stage r l) 1 = num n
  ptr : reg (stage r l) 12 = ofileAddr idx
  address : reg (stage r l) 14 = buf
  proc : reg (stage r l) 15 = Roles.procAddr slot
  room : Space (r.state l).cpu.external (reg (stage r l) 4) 11
  resume : ∀ t value count, count ≤ 4096 → SyscallResult r l t root 0x2026d1 (reg (stage r l) 4) value
    (ReadMask (reg (stage r l) 4) 0 count) → Returning r k t false ret

theorem sys_read_call {n : Nat} (o : Ordinary r)
    (a : ReadInput r k l root ret slot idx buf n) (tables : LiveTables (r.state k).cpu.external)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val) :
    ReadCall r k (l+5) root ret slot idx i buf n := by
  have bd := ofileAddr_bounds idx
  have ix := ofile8_toNat idx
  have loc := position_val idx
  have b : Changed r l root 0x2026bf 7
      (num (ramReadU32 (r.state l).cpu.external (ofileAddr idx+8)).toNat) :=
    loadField o a.dest 7 (.sib 12 none 0 (.d8 8)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r l) 12+8 = _; rw [a.ptr])
      ((staticLive a.over.frame tables).backed (by omega) (by omega))
  have before := a.over.trans (.plain b.still)
  have c : Changed r (l+1) root 0x2026c4 6 (filePosition (r.state (l+1)).cpu.external idx) :=
    Dispatch.load64Step o b.dest 0x49 (by decide) 6 (.sib 12 none 0 (.d8 16)) (by decide)
      rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=positionAddr idx)
      (by change reg (stage r (l+1)) 12 + 16 = _; rw [b.other 12 (by decide),a.ptr]; rfl)
      ((staticLive before.frame tables).backed (by omega) (by omega))
  have d : Changed r (l+2) root 0x2026c9 2 0x629980 :=
    mov32Imm32Step o c.dest 0xba (by unfold MovImmOpcode; decide) 0x629980
      (by constructor; decide; decide; kernel_rfl)
  have e : Changed r (l+3) root 0x2026cc 1 (reg (stage r (l+3)) 3) :=
    mov64RRStep o d.dest 0x48 0xd9 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have prior := ((b.still.trans c.still).trans d.still).trans e.still
  have space := a.room.move (mem':=(r.state (l+4)).cpu.external) (fun _ x => x.transport prior.frame)
  have kept (j : BitVec 5) (j1 : j ≠ 1) (j2 : j ≠ 2) (j6 : j ≠ 6) (j7 : j ≠ 7) :
      reg (stage r (l+4)) j = reg (stage r l) j := by
    rw [e.other j j1,d.other j j2,c.other j j6,b.other j j7]
  have call0 : Pushed r (l+4) root 0x203380 (reg (stage r l) 4-8) 0x2026d1 :=
    call o e.dest (by rw [kept 4 (by decide) (by decide) (by decide) (by decide)]) space.fst
      0xcaf (by constructor; decide; decide; kernel_rfl) (by decide)
  have room : Space (r.state (l+5)).cpu.external (reg (stage r (l+5)) 4) 11 := by
    rw [call0.ptr]; exact space.rest.move (fun _ x => call0.keep x)
  have ent : Entering r (l+5) root 0x203380 0x2026d1 7 :=
    ⟨call0.dest,.start (room.limit (by decide))
      (by rw [call0.ptr]; exact ⟨call0.keep call0.entry,call0.top⟩),by decide⟩
  refine ⟨ent,(a.over.trans (.plain prior)).trans call0.over,call0.high.trans (prior.high.trans a.high),
    ?_,?_,?_,?_,?_,?_,?_,room,?_⟩
  · rw [lo,call0.regs 7 (by decide),e.other 7 (by decide),d.other 7 (by decide),c.other 7 (by decide),
      b.val,num_word_eq_memLoad32,lo_of_setWidth64,staticLoad a.over.frame _ _ (by omega)]
    exact which
  · rw [call0.regs 6 (by decide),e.other 6 (by decide),d.other 6 (by decide),c.val]
    exact staticLoad before.frame _ _ (by omega)
  · rw [call0.regs 2 (by decide),e.other 2 (by decide),d.val]
  · rw [call0.regs 1 (by decide),e.val,d.other 3 (by decide),c.other 3 (by decide),
      b.other 3 (by decide),a.count]
  · rw [call0.regs 12 (by decide),kept 12 (by decide) (by decide) (by decide) (by decide),a.ptr]
  · rw [call0.regs 14 (by decide),kept 14 (by decide) (by decide) (by decide) (by decide),a.address]
  · rw [call0.regs 15 (by decide),kept 15 (by decide) (by decide) (by decide) (by decide),a.proc]
  · intro t value count cap result
    have pos := result.rsp
    rw [call0.ptr,BitVec.sub_add_cancel] at pos
    have fl := result.flow
    rw [call0.ptr] at fl
    have top := sub8Bound call0.entry
    refine a.stack.keep ⟨Pipes.Above.trans (spillAway call0 prior) ?_,pos⟩ (by intro bad; cases bad)
    intro x lo hi
    exact fl.frame x (.inl hi) (fun bad => by have := call0.entry.lo; unfold ReadMask StackPart at bad; omega)

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t n : Nat} {root ret sp : Word}
  {idx : Fin 128} {i : Slot} {m : Ram}

def appendByte (m : Ram) (idx : Fin 128) := memLoad m (ofileAddr idx+13) 8
def writePosition (m : Ram) (idx : Fin 128) (i : Slot) : Word :=
  if appendByte m idx &&& 4 = 0 then filePosition m idx else sizeWord m i

structure WriteOffset (r : KernelRun) (k l : Nat) (root : Word) (idx : Fin 128) (i : Slot) : Prop where
  dest : Reached r l root 0x202829
  flow : Flow r k l (RangeMask (positionAddr idx) 8)
  keep : ∀ j, j ≠ 0 → reg (stage r l) j = reg (stage r k) j
  offset : filePosition (r.state l).cpu.external idx = writePosition (r.state k).cpu.external idx i

theorem sys_write_append (o : Ordinary r) (h : Reached r k root 0x20280c)
    (file : reg (stage r k) 14 = ofileAddr idx)
    (tables : LiveTables (r.state k).cpu.external) (live : Resident (r.state k).cpu.external)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val) :
    ∃ l, WriteOffset r k l root idx i := by
  have bd := ofileAddr_bounds idx
  have z8 := ofile8_toNat idx
  have z13 : (ofileAddr idx+13).toNat = (ofileAddr idx).toNat+13 :=
    Pipes.small_add (a:=ofileAddr idx) (i:=13) (by omega)
  have loc := position_val idx
  obtain ⟨a,az⟩ := testMem8Imm8RexStep o h 0x41 (by decide) (.base 14 (.d8 13))
    (by decide) rfl rfl 4 (by constructor; decide; decide; kernel_rfl)
    (a:=ofileAddr idx+13) (by change reg (stage r k) 14+13 = _; rw [file])
    (tables.backed (by omega) (by omega))
  change cc _ 4 = decide (appendByte (r.state k).cpu.external idx &&& 4 = 0) at az
  have b := cond8 o a.dest 4 0x16 _ az (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := a.still.trans b.still
  by_cases normal : appendByte (r.state k).cpu.external idx &&& 4 = 0
  · rw [decide_eq_true normal] at b
    refine ⟨k+2,b.dest,.plain st,fun j _ => (b.regs j).trans (a.regs j),?_⟩
    rw [writePosition,ite_eq_left normal]
    exact stillMemLoadEq st _ _ (by omega)
  rw [decide_eq_false normal] at b
  have c : Changed r (k+2) root 0x202817 0
      (num (ramReadU32 (r.state (k+2)).cpu.external (ofileAddr idx+8)).toNat) :=
    loadField o b.dest 0 (.base 14 (.d8 8)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (k+2)) 14+8 = _; rw [b.regs,a.regs,file])
      ((tables.flow (P:=StackPart 0) (.plain st)).backed (by omega) (by omega))
  have ib := i.isLt
  have value : reg (stage r (k+3)) 0 = num i.val := by
    unfold ofileIdx at which
    rw [c.val,num_word_eq_memLoad32,stillMemLoadEq st _ _ (by omega),which,ofNat32_setWidth64 (by omega)]
  have d : Changed r (k+3) root 0x20281e 0
      (BitVec.ofInt 64 ((reg (stage r (k+3)) 0).toInt * ((0x2068#32).signExtend 64).toInt)) :=
    imul64Imm32Step o c.dest 0x48 0xc0 (by decide) rfl 8296 (by constructor; decide; decide; kernel_rfl)
  have st4 := (st.trans c.still).trans d.still
  have il := inodeAt_val i
  have sz : (inodeAt i+8).toNat = (inodeAt i).toNat+8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  have e : Changed r (k+4) root 0x202825 0 (sizeWord (r.state (k+4)).cpu.external i) :=
    Dispatch.load64Step o d.dest 0x48 (by decide) 0 (.base 0 (.d32 0x222ae8))
      (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=inodeAt i+8)
      (by change reg (stage r (k+4)) 0 + num 0x222ae8 = inodeAt i + num 8
          rw [d.val,value,inode_imul_stride,inodeAt,num_add,num_add]; exact congrArg num (by omega))
      ((live.flow (P:=StackPart 0) (.plain st4)).backed (by omega) (by omega))
  have st5 := st4.trans e.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) : reg (stage r (k+5)) j = reg (stage r k) j := by
    rw [e.other j j0,d.other j j0,c.other j j0,b.regs,a.regs]
  obtain ⟨f,fr,flow,after⟩ := Dispatch.store64Step o e.dest 0x49 (by decide) 0 (.base 14 (.d8 16))
    (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (a:=positionAddr idx) (P:=RangeMask (positionAddr idx) 8)
    (by change reg (stage r (k+5)) 14 + 16 = _; rw [keep 14 (by decide),file]; rfl)
    ((tables.flow (P:=StackPart 0) (.plain st5)).writable (by omega) (by omega)) (by omega)
    (by intro j hj; have := Pipes.small_add (a:=positionAddr idx) (i:=j) (by omega); exact ⟨by omega,by omega⟩)
  refine ⟨k+6,f,(Flow.plain st5).trans flow,fun j j0 => (fr j).trans (keep j j0),?_⟩
  rw [writePosition,ite_eq_right normal]
  exact (memLoad_after_store_self after (by omega) (by decide) (by decide)).trans
    (e.val.trans (stillMemLoadEq st4 _ _ (by omega)))

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t n : Nat} {root ret sp buf : Word}
  {idx : Fin 128} {i : Slot} {slot : Fin 16} {m : Ram}

structure WriteCall (r : KernelRun) (k l : Nat) (root ret : Word)
    (idx : Fin 128) (i : Slot) (n : Nat) (sp : Word) : Prop where
  entry : Entering r l root 0x203470 0x20283e 15
  ino : lo (stage r l) 7 = BitVec.ofNat 32 i.val
  offset : reg (stage r l) 6 = writePosition (r.state k).cpu.external idx i
  src : reg (stage r l) 2 = 0x629980
  count : reg (stage r l) 1 = num n
  file : reg (stage r l) 14 = ofileAddr idx
  stack : reg (stage r l) 4 = sp - 8
  cursor : filePosition (r.state l).cpu.external idx = writePosition (r.state k).cpu.external idx i
  flow : Flow r k l (fun x => StackPart sp x ∨ RangeMask (positionAddr idx) 8 x)
  resume : ∀ entry t, Returning r entry k true ret →
    Pipes.Back r l t root 0x20283e (sp-8) → Returning r entry t true ret

theorem sys_write_call (o : Ordinary r) (h : Reached r k root 0x20280c)
    (file : reg (stage r k) 14 = ofileAddr idx)
    (count : reg (stage r k) 3 = num n)
    (tables : LiveTables (r.state k).cpu.external) (live : Resident (r.state k).cpu.external)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (space : Space (r.state k).cpu.external (reg (stage r k) 4) 16) :
    ∃ l, WriteCall r k l root ret idx i n (reg (stage r k) 4) := by
  obtain ⟨l,a⟩ := sys_write_append o h file tables live which
  have bd := ofileAddr_bounds idx
  have ix := ofile8_toNat idx
  have loc := position_val idx
  have b : Changed r l root 0x20282d 7
      (num (ramReadU32 (r.state l).cpu.external (ofileAddr idx+8)).toNat) :=
    loadField o a.dest 7 (.base 14 (.d8 8)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r l) 14+8 = _; rw [a.keep 14 (by decide),file])
      ((tables.flow a.flow).backed (by omega) (by omega))
  have before := a.flow.trans (.plain b.still)
  have c : Changed r (l+1) root 0x202831 6 (filePosition (r.state (l+1)).cpu.external idx) :=
    Dispatch.load64Step o b.dest 0x49 (by decide) 6 (.base 14 (.d8 16)) (by decide)
      rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=positionAddr idx)
      (by change reg (stage r (l+1)) 14 + 16 = _; rw [b.other 14 (by decide),a.keep 14 (by decide),file]; rfl)
      ((tables.flow before).backed (by omega) (by omega))
  have d : Changed r (l+2) root 0x202836 2 0x629980 :=
    mov32Imm32Step o c.dest 0xba (by unfold MovImmOpcode; decide) 0x629980
      (by constructor; decide; decide; kernel_rfl)
  have e : Changed r (l+3) root 0x202839 1 (reg (stage r (l+3)) 3) :=
    mov64RRStep o d.dest 0x48 0xd9 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have prior := ((b.still.trans c.still).trans d.still).trans e.still
  have pre := a.flow.trans (.plain prior)
  have room := space.move (mem':=(r.state (l+4)).cpu.external) (fun _ x => pre.cell x)
  have kept (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j2 : j ≠ 2) (j6 : j ≠ 6) (j7 : j ≠ 7) :
      reg (stage r (l+4)) j = reg (stage r k) j := by
    rw [e.other j j1,d.other j j2,c.other j j6,b.other j j7,a.keep j j0]
  have call0 : Pushed r (l+4) root 0x203470 (reg (stage r k) 4-8) 0x20283e :=
    call o e.dest (by rw [kept 4 (by decide) (by decide) (by decide) (by decide) (by decide)]) room.fst
      0xc32 (by constructor; decide; decide; kernel_rfl) (by decide)
  have top := sub8Bound call0.entry
  have endFlow : Flow r (l+4) (l+5) (StackPart (reg (stage r k) 4)) := .push call0 top
  have ent : Entering r (l+5) root 0x203470 0x20283e 15 :=
    ⟨call0.dest,.start (by rw [call0.ptr]; exact room.rest.move (fun _ x => call0.keep x))
      (by rw [call0.ptr]; exact ⟨call0.keep call0.entry,call0.top⟩),by decide⟩
  refine ⟨l+5,ent,?_,?_,?_,?_,?_,call0.ptr,?_,?_,?_⟩
  · rw [lo,call0.regs 7 (by decide),e.other 7 (by decide),d.other 7 (by decide),c.other 7 (by decide),
      b.val,num_word_eq_memLoad32,lo_of_setWidth64,flowMemLoadEq a.flow _ _ (by omega) ?_]
    · exact which
    · intro j hj hit
      have := Pipes.small_add (a:=ofileAddr idx + 8) (i:=j) (by omega)
      unfold RangeMask at hit
      omega
  · rw [call0.regs 6 (by decide),e.other 6 (by decide),d.other 6 (by decide),c.val]
    exact (stillMemLoadEq b.still (positionAddr idx) 64 (by omega)).trans a.offset
  · rw [call0.regs 2 (by decide),e.other 2 (by decide),d.val]
  · rw [call0.regs 1 (by decide),e.val,d.other 3 (by decide),c.other 3 (by decide),
      b.other 3 (by decide),a.keep 3 (by decide),count]
  · rw [call0.regs 14 (by decide),kept 14 (by decide) (by decide) (by decide) (by decide) (by decide),file]
  · exact (stackLoad endFlow _ _ (by omega)).trans
      ((stillMemLoadEq prior (positionAddr idx) 64 (by omega)).trans a.offset)
  · exact (pre.allow fun _ h0 => Or.inr h0).trans (endFlow.allow fun _ h0 => Or.inl h0)
  · intro entry t prev back
    have high := room.fst.lo
    have above : Pipes.Above (r.state (l+5)).cpu.external (r.state k).cpu.external (reg (stage r k) 4) := by
      intro x lo hi
      rw [endFlow.frame x (.inl hi) (fun hx => Nat.not_lt_of_ge lo hx.2)]
      exact pre.frame x (.inl hi) (by unfold RangeMask; omega)
    refine restoreCaller prev above ?_ back
    intro _ j hj
    rcases hj with rfl|rfl|rfl <;> rw [call0.regs _ (by decide),
      kept _ (by decide) (by decide) (by decide) (by decide) (by decide)]

end Ramfs

namespace Ramfs
variable {m m' : Ram} {i : Slot} {b j n : Nat}

structure SameDisk (m' m : Ram) : Prop where
  low : ∀ x : Word, x.toNat < 0x629980 → m'[x]? = m[x]?
  high : High m' m

theorem SameDisk.load (s : SameDisk m' m) (a : Word) (bits : Nat)
    (top : a.toNat + bits/8 ≤ 0x629980) : memLoad m' a bits = memLoad m a bits := by
  apply memLoad_eq_of_bytes
  intro j hj
  exact s.low _ (by rw [Pipes.small_add (by omega)]; omega)

structure SameFilesystem (m' m : Ram) : Prop where
  low : ∀ x : Word, x.toNat < 0x629980 → (x.toNat < 0x211d60 ∨ 0x222ae0 ≤ x.toNat) →
    m'[x]? = m[x]?
  high : High m' m

theorem SameDisk.filesystem (s : SameDisk m' m) : SameFilesystem m' m :=
  ⟨fun x hx _ => s.low x hx,s.high⟩

theorem SameFilesystem.load (s : SameFilesystem m' m) (a : Word) (bits : Nat)
    (top : a.toNat+bits/8 ≤ 0x629980) (whereAt : a.toNat+bits/8 ≤ 0x211d60 ∨ 0x222ae0 ≤ a.toNat) :
    memLoad m' a bits = memLoad m a bits := by
  apply memLoad_eq_of_bytes
  intro j hj
  have := Pipes.small_add (a:=a) (i:=j) (by omega)
  exact s.low _ (by omega) (by omega)

theorem SameFilesystem.size (s : SameFilesystem m' m) (i : Slot) : fileSize m' i = fileSize m i := by
  have := inodeAt_val i
  have := i.isLt
  have loc : (inodeAt i+8).toNat = (inodeAt i).toNat+8 := Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  rw [fileSize,sizeWord,s.load _ _ (by omega) (by omega)]; rfl

theorem SameFilesystem.number (s : SameFilesystem m' m) (i : Slot) (hj : j < 2048) :
    blockNo m' i j = blockNo m i j := by
  have := inodeAt_val i
  have := i.isLt
  have := Pipes.small_add (a:=inodeAt i) (i:=104+4*j) (by omega)
  rw [blockNo,s.load _ _ (by unfold num; omega) (by unfold num; omega)]; rfl

private theorem SameFilesystem.own (s : SameFilesystem m' m) (i : Slot) (j b : Nat) :
    owns m' i j b ↔ owns m i j b := by
  by_cases hj : j < 2048
  · rw [owns,owns,s.number i hj]
  · simp [owns,hj]

theorem SameFilesystem.inv (s : SameFilesystem m' m) (h : RamfsInvariants m) : RamfsInvariants m' := by
  have wc : wordCount m' = wordCount m := by
    rw [wordCount,s.load _ _ (by decide) (by decide)]; rfl
  have ct : capacity m' = capacity m := by rw [capacity,wc]; rfl
  have gen (i : Slot) : generation m' i = generation m i :=
    s.load _ _ (by have := inodeAt_val i; have := i.isLt; omega) (by have := inodeAt_val i; omega)
  constructor
  · rw [wc,hint,s.load _ _ (by decide) (by decide)]; exact h.cursor
  · intro i; rw [s.size]; exact h.size i
  · intro i nz
    have := inodeAt_val i
    have := i.isLt
    have loc : (inodeAt i+24).toNat = (inodeAt i).toNat+24 := Pipes.small_add (a:=inodeAt i) (i:=24) (by omega)
    rw [gen] at nz
    rw [parent,s.load _ _ (by omega) (by omega)]
    exact h.parents i nz
  · intro i j b own
    rw [s.own] at own
    rw [gen,s.size,ct]
    exact h.valid own
  · intro i j u v b x y
    exact h.unique ((s.own i j b).mp x) ((s.own u v b).mp y)
  · intro b nz le
    rw [ct] at le
    have cap : capacity m ≤ 262144*64 := Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
    have loc : (num (0x429300 + 8*((b-1)/64))).toNat = 0x429300 + 8*((b-1)/64) := by
      rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have mark : marked m' b ↔ marked m b := by rw [marked,marked,s.load _ _ (by omega) (by omega)]
    simp only [mark,h.bitmap b nz le,s.own]

theorem SameFilesystem.pages (s : SameFilesystem m' m) (p : ReadPool m) : ReadPool m' := by
  refine ⟨⟨p.boot.lo,p.boot.hi,?_⟩,?_⟩
  · intro j hj
    rw [s.low _ (by rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
                    change 0x20d000+j < 0x629980; omega) (by
      rw [Pipes.small_add (by change 0x20d000+j < 0x1600000; omega)]
      left; change 0x20d000+j < 0x211d60; omega)]
    exact p.boot.live j hj
  · intro b nz le j hj
    rw [capacity,wordCount,s.load _ _ (by decide) (by decide)] at le
    have v := p.pages b nz le j hj
    have a : blockAddr m' b j = blockAddr m b j := by
      rw [blockAddr,pool,s.load _ _ (by decide) (by decide)]; rfl
    rw [a,s.high _ (.inr v.1)]
    exact v

theorem SameFilesystem.byte (s : SameFilesystem m' m) (inv : RamfsInvariants m) (p : ReadPool m)
    (i : Slot) (hj : j < fileSize m i) : ramfsByte m' i j = ramfsByte m i j := by
  have := inv.size i
  have page : j/4096 < 2048 := by omega
  simp only [ramfsByte,s.number i page]
  split
  · rfl
  · rename_i nz
    have own : owns m i (j/4096) (blockNo m i (j/4096)) := ⟨page,nz,rfl⟩
    have hi := (p.pages _ nz (inv.valid own).2.2.2 (j%4096) (by omega)).1
    have addr (b j : Nat) : blockAddr m' b j = blockAddr m b j := by
      rw [blockAddr,pool,s.load _ _ (by decide) (by decide)]; rfl
    rw [physical,addr]
    exact congrArg (fun o : Option UInt8 => o.getD 0) (s.high _ (.inr hi))

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k : Nat} {root p : Word} {idx : Fin 128}

private theorem addPosition (o : Ordinary r) (h : Reached r k root p) (src : BitVec 3)
    (am : AddrMode) (hv : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 1)
    (part : Slice p (0x49 :: 0x01 :: am.modrm src :: am.tail))
    (eq : am.addr (stage r k) (p + num (3 + am.tail.length)) = positionAddr idx)
    (tables : LiveTables (r.state k).cpu.external) :
    Reached r (k+1) root (p + num (3 + am.tail.length)) ∧
    (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) (RangeMask (positionAddr idx) 8) ∧
    filePosition (r.state (k+1)).cpu.external idx = filePosition (r.state k).cpu.external idx +
      reg (stage r k) (gprNumber 0 0 src) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have ib := ofileAddr_bounds idx
  have loc := position_val idx
  have wr := tables.writable (a:=positionAddr idx) (n:=8) (by omega) (by omega)
  have w : Writable (stage r k).external.ram (positionAddr idx) 8 := by rw [stage_ram]; exact wr
  rw [←eq] at w
  obtain ⟨t,st⟩ := store h (p+num (3+am.tail.length))
    (memLoad (stage r k).external (am.addr (stage r k) (p + num (3+am.tail.length))) 64 +
      reg (stage r k) (gprNumber 0 0 src)) w
    (add_m64_r64_effect_step_data p 0x49 (by decide) src am hv hx.symm hb.symm)
    (add_m64_r64_effect_exact_data p 0x49 (by decide) src am hv hx.symm hb.symm)
    ⟨h.pc,w.valid root,w.toBacked⟩ part (Lift.applyWrites_mem_external _ _ _) rfl
    (by intro j; simp)
  rw [eq] at st w
  rw [Backed.load (n:=64) w.toBacked,stage_ram] at st
  obtain ⟨pc,regs,flow,written⟩ := Dispatch.lowStoreFlow (P:=RangeMask (positionAddr idx) 8) o h.covered st
    (by omega) (by intro j hj; have := Pipes.small_add (a:=positionAddr idx) (i:=j) (by omega)
                   exact ⟨by omega,by omega⟩)
  exact ⟨pc,regs,flow,memLoad_after_store_self written (by omega) (by decide) (by decide)⟩

theorem sys_read_commit (o : Ordinary r) (h : Reached r k root 0x2026f6)
    (file : reg (stage r k) 12 = ofileAddr idx) (tables : LiveTables (r.state k).cpu.external) :
    Reached r (k+1) root 0x2026fb ∧ (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) (RangeMask (positionAddr idx) 8) ∧
    filePosition (r.state (k+1)).cpu.external idx = filePosition (r.state k).cpu.external idx +
      reg (stage r k) 3 :=
  addPosition o h 3 (.sib 12 none 0 (.d8 16)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r k) 12 + 16 = _; rw [file]; rfl) tables

theorem sys_write_commit (o : Ordinary r) (h : Reached r k root 0x202843)
    (file : reg (stage r k) 14 = ofileAddr idx) (tables : LiveTables (r.state k).cpu.external) :
    Reached r (k+1) root 0x202847 ∧ (∀ j, reg (stage r (k+1)) j = reg (stage r k) j) ∧
    Flow r k (k+1) (RangeMask (positionAddr idx) 8) ∧
    filePosition (r.state (k+1)).cpu.external idx = filePosition (r.state k).cpu.external idx +
      reg (stage r k) 0 :=
  addPosition o h 0 (.base 14 (.d8 16)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
    (by change reg (stage r k) 14 + 16 = _; rw [file]; rfl) tables

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l t n : Nat} {root ret buf : Word} {slot : Fin 16}
  {idx : Fin 128} {i : Slot} {live : Present} {d : Harness.Pipe}

structure QuietPipes (r : KernelRun) (k l : Nat) : Prop where
  order : k ≤ l
  steps : ∀ j, k ≤ j → j < l → NoIssue r j ∧ ∀ d, Pipes.Stationary r j d

theorem QuietPipes.trans (a : QuietPipes r k l) (b : QuietPipes r l t) : QuietPipes r k t := by
  refine ⟨Nat.le_trans a.order b.order,fun j lo hi => ?_⟩
  by_cases h : j < l
  · exact a.steps j lo h
  exact b.steps j (by omega) hi

theorem QuietPipes.over (a : Pipes.Over r k l) : QuietPipes r k l := by
  refine ⟨a.order,fun j lo hi => ⟨a.quiet j lo hi,?_⟩⟩
  have stays : Pipes.Stays r j := fun x hx => a.static j lo hi x (by omega)
  exact stays.all

theorem QuietPipes.ofFlow {P : Word → Prop} (a : Flow r k l P)
    (off : ∀ d : Harness.Pipe, ∀ x : Word, (Pipes.base d).toNat ≤ x.toNat →
      x.toNat < (Pipes.base d).toNat + 4120 → ¬ P x) : QuietPipes r k l :=
  ⟨a.order,fun j lo hi => ⟨a.quiet j lo hi,fun d => flowStationary a d (off d) j lo hi⟩⟩

theorem QuietPipes.waits (a : QuietPipes r k l) (frames : Pipes.Frames r k 0) :
    Pipes.Waits r k 0 (l-k) := by
  have walk (i : Nat) (le : k+i ≤ l) : Pipes.Waits r k 0 i := by
    induction i with
    | zero => exact .refl frames
    | succ i ih =>
      have prev := ih (by omega)
      have step := a.steps (k+i) (by omega) (by omega)
      exact prev.add (.of_all prev.frames step.2) step.1
  exact walk _ (by have := a.order; omega)

def requestedRead (m : Ram) (idx : Fin 128) (i : Slot) (n : Nat) :=
  readLen m i (filePosition m idx).toNat n

structure ReadBuffer (r : KernelRun) (k t : Nat) (root ret : Word) (slot : Fin 16)
    (idx : Fin 128) (i : Slot) (buf : Word) (n : Nat) (live : Present) (d : Harness.Pipe) : Prop where
  pc : Reached r t root 0x2026d1
  stack : Returning r k t false ret
  room : Space (r.state t).cpu.external (reg (stage r t) 4) 12
  result : reg (stage r t) 0 = num n
  file : reg (stage r t) 12 = ofileAddr idx
  proc : reg (stage r t) 15 = Roles.procAddr slot
  address : reg (stage r t) 14 = buf
  cap : n ≤ 4096
  same : SameDisk (r.state t).cpu.external (r.state k).cpu.external
  quiet : QuietPipes r k t
  ctx : Transfer.CopyContext r t root slot live buf n
  area : Pipes.Area (r.state t).cpu.external d
  bytes : ∀ j < n, (r.state t).cpu.external[Pipes.scratch j]? =
    some (ramfsByte (r.state k).cpu.external i ((filePosition (r.state k).cpu.external idx).toNat+j))

theorem sys_read_buffer (o : Ordinary r) (a : ReadCall r k l root ret slot idx i buf n)
    (ctx : Transfer.CopyContext r k root slot live buf n) (area : Pipes.Area (r.state k).cpu.external d)
    (cap : n ≤ 4096) (res : Resident (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external) :
    ∃ t, ReadBuffer r k t root ret slot idx i buf (requestedRead (r.state k).cpu.external idx i n) live d := by
  let off := (filePosition (r.state k).cpu.external idx).toNat
  let len := requestedRead (r.state k).cpu.external idx i n
  have disk : SameDisk (r.state l).cpu.external (r.state k).cpu.external :=
    ⟨fun x hx => a.over.frame x (by omega),a.high.ram⟩
  have eq : readLen (r.state l).cpu.external i off (num n).toNat = len := by
    rw [readLen,disk.filesystem.size,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]; rfl
  have le : len ≤ n := Nat.min_le_left _ _
  have less : len ≤ 4096 := by omega
  have mem : Resident (r.state l).cpu.external := by
    intro x lo hi
    rw [disk.low x (by omega)]
    exact res x lo hi
  have ar := a.over.frame.area area
  have dst : Clearable (r.state l).cpu.external 0x629980 len := by
    refine ⟨by decide,by change 0x629980+len ≤ 0x1600000; omega,?_⟩
    intro j hj
    have x := Pipes.scratchVal (i:=j) (by unfold Harness.chunkMax; omega)
    exact ar (Pipes.scratch j) (.inr ⟨by omega,by unfold Harness.chunkMax; omega⟩)
  have run := ramfs_read_kernel_scratch o a.entry (a.room.limit (by decide)) mem (ctx.map.keep a.high) (disk.filesystem.pages pages)
    (disk.filesystem.inv inv) a.ino a.offset a.target a.count
  rw [show readLen (r.state l).cpu.external i (filePosition (r.state k).cpu.external idx).toNat
    (num n).toNat = len from eq] at run
  obtain ⟨t,endAt,copied⟩ := run dst less
  have f := endAt.flow
  have top := a.entry.stack.words.first.hi
  have high : Held r l t := by
    refine ⟨fun x hx => f.frame x (.inr hx) ?_,f.fixed⟩
    unfold remoteByte at hx
    unfold ReadMask StackPart
    omega
  have allHigh := high.trans a.high
  have same : SameDisk (r.state t).cpu.external (r.state k).cpu.external :=
    ⟨fun x hx => (f.frame x (.inl (by omega)) (by unfold ReadMask StackPart; omega)).trans
      (disk.low x hx),allHigh.ram⟩
  refine ⟨t,endAt.dest,a.resume t _ len less endAt,?_,endAt.rax,?_,?_,?_,less,same,?_,?_,?_,?_⟩
  · rw [endAt.rsp]
    change Cell _ (_+8-8) ∧ Space _ (_+8-8) 11
    rw [BitVec.add_sub_cancel]
    exact ⟨f.cell a.entry.stack.words.first.toCell,flowSpace f a.room⟩
  · rw [endAt.callee 12 (by decide) (by decide),a.ptr]
  · rw [endAt.callee 15 (by decide) (by decide),a.proc]
  · rw [endAt.callee 14 (by decide) (by decide),a.address]
  · refine (QuietPipes.over a.over).trans (.ofFlow f ?_)
    intro e x _ hi
    have := Pipes.baseLow e
    unfold ReadMask StackPart; omega
  · exact ⟨ctx.map.keep allHigh,ctx.words.preserve (fun x hx => same.low x (by omega)),
      Transfer.keptTables allHigh.ram ctx.sparse,fun j hj => ctx.span j (by omega),
      fun j hj => ctx.resident.move ctx.span allHigh.ram j (by omega)⟩
  · exact fun x hx => f.live x (.inl hx.bounds.2) (ar x hx)
  · intro j hj
    have byte := copied.byte j hj
    rw [Nat.zero_add] at byte
    have size : off+j < fileSize (r.state k).cpu.external i := by
      change j < min n (fileSize (r.state k).cpu.external i-off) at hj
      omega
    exact byte.trans (congrArg some (disk.filesystem.byte inv pages i size))

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l n : Nat} {root sp buf : Word} {slot : Fin 16}
  {live : Present} {d : Harness.Pipe}

private theorem copyEmpty (o : Ordinary r)
    (a : AtCall r k root 0x205b90 0x2026e7 sp (Roles.procAddr slot) buf 0x629980 (num 0))
    (room : Space (r.state k).cpu.external sp 11) :
    ∃ t, Pipes.Back r k t root 0x2026e7 sp ∧ reg (stage r t) 0 = 0 ∧
      Direct.Moved r k t Pipes.scratch (Transfer.userByte slot buf) 0 (StackPart sp) := by
  obtain ⟨back,zero,fl⟩ := Transfer.emptyProcedure (d := true) (hub := 0x629980) (buf := buf)
    o a (by decide) room
  exact ⟨_,back,zero,fl.allow (fun _ hx => .inl hx),fun _ hj => False.elim (by omega)⟩

theorem copyFileBytes (o : Ordinary r)
    (a : AtCall r k root 0x205b90 0x2026e7 sp (Roles.procAddr slot) buf 0x629980 (num n))
    (room : Space (r.state k).cpu.external sp 11)
    (ctx : Transfer.CopyContext r k root slot live buf n)
    (area : Pipes.Area (r.state k).cpu.external d) (cap : n ≤ 4096) :
    ∃ t, Pipes.Back r k t root 0x2026e7 sp ∧ reg (stage r t) 0 = 0 ∧
      Direct.Moved r k t Pipes.scratch (Transfer.userByte slot buf) n (StackPart sp) := by
  by_cases zero : n = 0
  · subst n
    exact copyEmpty o a room
  have batch := Transfer.toBatch slot ctx.span cap area ctx.resident
  exact ⟨_,Transfer.procedure (d:=true) (buf:=buf) o a (by decide) room ctx.map ctx.words ctx.sparse
    ctx.span (Nat.pos_of_ne_zero zero) cap batch (Transfer.toBegins slot buf)⟩

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l t n : Nat} {root ret buf asked : Word} {slot : Fin 16}
  {fd : Fin 32} {idx : Fin 128} {i : Slot} {live : Present} {d : Harness.Pipe}

theorem readCopied (o : Ordinary r) (h : Reached r t root 0x2026e7)
    (zero : reg (stage r t) 0 = 0) : Resumed r t (t+4) root 0x2026f6 := by
  have a : Changed r t root 0x2026ea 1 (reg (stage r t) 0) :=
    mov64RRStep o h 0x48 0xc1 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (t+1) root 0x2026f1 0 0xfffffffffffffff2 :=
    Trap.mov64Imm32Step o a.dest 0x48 0xc0 (by decide) rfl rfl 0xfffffff2 (by constructor; decide; decide; kernel_rfl)
  obtain ⟨c,flag⟩ := isEmpty1 o b.dest (by constructor; decide; decide; kernel_rfl)
  have ok : cc (stage r (t+3)) 5 = false := by
    rw [cc,condHolds_5,←condHolds_4,←cc,flag,b.other 1 (by decide),a.val,zero]; rfl
  have e := cond8 o c.dest 5 0x90 false ok (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨((a.still.trans b.still).trans c.still).trans e.still,e.dest,?_,
    (e.regs 0).trans ((c.regs 0).trans b.val)⟩
  intro j hc
  have ne : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hc
  have one : j ≠ 1 := by rintro rfl; exact (by decide : ¬callee 1) hc
  exact (e.regs j).trans ((c.regs j).trans ((b.other j ne).trans (a.other j one)))

structure FileOutput (r : KernelRun) (k t : Nat) (root ret : Word) (slot : Fin 16)
    (idx : Fin 128) (i : Slot) (buf : Word) (n : Nat) (live : Present) : Prop where
  pc : Reached r t root 0x2026f6
  stack : Returning r k t false ret
  result : reg (stage r t) 3 = num n
  file : reg (stage r t) 12 = ofileAddr idx
  quiet : QuietPipes r k t
  span : Span live buf.toNat n
  low : ∀ x : Word, x.toNat < 0x629980 → (r.state t).cpu.external[x]? = (r.state k).cpu.external[x]?
  bytes : ∀ j < n, (r.state t).cpu.external[Transfer.userByte slot buf j]? =
    some (ramfsByte (r.state k).cpu.external i ((filePosition (r.state k).cpu.external idx).toNat+j))

theorem sys_read_output (o : Ordinary r) (s : ReadBuffer r k l root ret slot idx i buf n live d) :
    ∃ t, FileOutput r k t root ret slot idx i buf n live := by
  have a : Changed r l root 0x2026d4 3 (reg (stage r l) 0) :=
    mov64RRStep o s.pc 0x48 0xc3 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (l+1) root 0x2026d9 2 0x629980 :=
    mov32Imm32Step o a.dest 0xba (by unfold MovImmOpcode; decide) 0x629980 (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (l+2) root 0x2026dc 7 (reg (stage r (l+2)) 15) :=
    mov64RRStep o b.dest 0x4c 0xff (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have e : Changed r (l+3) root 0x2026df 6 (reg (stage r (l+3)) 14) :=
    mov64RRStep o c.dest 0x4c 0xf6 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have f : Changed r (l+4) root 0x2026e2 1 (reg (stage r (l+4)) 0) :=
    mov64RRStep o e.dest 0x48 0xc1 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have st := (((a.still.trans b.still).trans c.still).trans e.still).trans f.still
  have space := s.room.move (mem':=(r.state (l+5)).cpu.external) (fun _ x => x.transport st.frame)
  have keep (j : BitVec 5) (j1 : j ≠ 1) (j6 : j ≠ 6) (j7 : j ≠ 7) (j2 : j ≠ 2) :
      reg (stage r (l+5)) j = reg (stage r (l+1)) j := by
    rw [f.other j j1,e.other j j6,c.other j j7,b.other j j2]
  have push : Pushed r (l+5) root 0x205b90 (reg (stage r l) 4-8) 0x2026e7 :=
    call o f.dest (by rw [keep 4 (by decide) (by decide) (by decide) (by decide),a.other 4 (by decide)])
      space.fst 0x34a9 (by constructor; decide; decide; kernel_rfl) (by decide)
  have seen : AtCall r (l+6) root 0x205b90 0x2026e7 (reg (stage r l) 4-8)
      (Roles.procAddr slot) buf 0x629980 (num n) := by
    refine ⟨push.dest,push.ptr,push.keep space.fst,push.top,?_,?_,?_,?_⟩
    · rw [push.regs 7 (by decide),f.other 7 (by decide),e.other 7 (by decide),c.val,
        b.other 15 (by decide),a.other 15 (by decide),s.proc]
    · rw [push.regs 6 (by decide),f.other 6 (by decide),e.val,c.other 14 (by decide),
        b.other 14 (by decide),a.other 14 (by decide),s.address]
    · rw [push.regs 2 (by decide),f.other 2 (by decide),e.other 2 (by decide),c.other 2 (by decide),b.val]
    · rw [push.regs 1 (by decide),f.val,e.other 0 (by decide),c.other 0 (by decide),
        b.other 0 (by decide),a.other 0 (by decide),s.result]
  have pre := (Pipes.Over.plain st).trans push.over
  have high := push.high.trans st.high
  have ctx : Transfer.CopyContext r (l+6) root slot live buf n :=
    ⟨s.ctx.map.keep high,s.ctx.words.move pre.frame,Transfer.keptTables high.ram s.ctx.sparse,s.ctx.span,
      s.ctx.resident.move s.ctx.span high.ram⟩
  obtain ⟨t,back,zero,mv⟩ := copyFileBytes o seen (space.rest.move (fun _ x => push.keep x))
    ctx (pre.frame.area s.area) s.cap
  have body : Pipes.Over r (l+6) t := by
    refine ⟨mv.flow.order,fun j lo hi x low => mv.flow.tick j lo hi x low ?_,mv.flow.quiet⟩
    rintro (stk|⟨v,hv,rfl⟩)
    · have := stk.1; omega
    · have := (Transfer.userByte_bounds slot ctx.span hv).1; omega
  have last := readCopied o back.dest zero
  have tail := (pre.trans body).trans (.plain last.still)
  have restored := restoreCaller s.stack (spillAway push st) (by intro w; cases w) back
  refine ⟨t+4,last.dest,checkRestore restored last,?_,?_,s.quiet.trans (.over tail),
    s.ctx.span,fun x hx => (tail.frame _ (by omega)).trans (s.same.low x hx),?_⟩
  · rw [last.regs 3 (by decide),back.keep 3 (by decide) (by decide),push.regs 3 (by decide),
      keep 3 (by decide) (by decide) (by decide) (by decide),a.val,s.result]
  · rw [last.regs 12 (by decide),back.keep 12 (by decide) (by decide),push.regs 12 (by decide),
      keep 12 (by decide) (by decide) (by decide) (by decide),a.other 12 (by decide),s.file]
  · intro j hj
    have loc := Pipes.scratchVal (i:=j) (Nat.lt_of_lt_of_le hj s.cap)
    have cap := s.cap
    rw [last.still.high.ram _ (.inr (Transfer.userByte_bounds slot ctx.span hj).1),mv.copied j hj,
      pre.frame _ (by omega),s.bytes j hj]

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l t n : Nat} {root ret sp buf asked : Word} {slot : Fin 16}
  {fd : Fin 32} {idx : Fin 128} {i : Slot} {live : Present} {d : Harness.Pipe}

private theorem emptyProbe (o : Ordinary r)
    (a : AtCall r k root 0x205890 0x2026ab sp (Roles.procAddr slot) buf (num 0) 1)
    (space : Cell (r.state k).cpu.external (sp-8)) :
    FileProbe r k (k+7) root sp ∧ reg (stage r (k+7)) 0 = 0 := by
  obtain ⟨back,zero,fl⟩ := Transfer.uaccess_ok_empty o a (by decide) space
  exact ⟨⟨back,Transfer.stackStatic fl,Transfer.stackHigh fl
    (by have := a.cell.hi; omega),fun _ => fl.cell⟩,zero⟩

theorem sys_read_input_zero (o : Ordinary r)
    (s : FileEntry r k root ret false 12 slot fd idx buf asked)
    (ok : flagsWord (r.state k).cpu.external idx &&& 3 ≠ 1) (zero : amount asked = 0) :
    ReadInput r k (k+49) root ret slot idx buf (amount asked) := by
  have a := fileReadCall (depth:=11) o s ok
  have at0 : AtCall r (k+38) root 0x205890 0x2026ab (reg (stage r (k+32)) 4 - 8)
      (Roles.procAddr slot) buf (num 0) 1 := by rw [←zero]; exact a.seen
  obtain ⟨back,ax⟩ := emptyProbe o at0 a.room.fst
  have res := afterCheck false o back.dest
  rw [ite_eq_left ax] at res
  have mem := fun x (c : Cell (r.state (k+38)).cpu.external x) => (back.cells x c).transport res.still.frame
  refine ⟨res.dest,checkRestore (a.resume _ back.toBack) res,(a.over.trans back.over).trans (.plain res.still),
    res.still.high.trans (back.high.trans a.high),?_,?_,?_,?_,?_⟩
  · change Space _ (reg (stage r (k+38+7+4)) 4) 12
    rw [res.regs 4 (by decide),back.ptr,BitVec.sub_add_cancel]
    exact ⟨mem _ a.seen.cell,a.room.move mem⟩
  · exact (res.regs 3 (by decide)).trans ((back.keep 3 (by decide) (by decide)).trans a.count)
  · exact (res.regs 12 (by decide)).trans ((back.keep 12 (by decide) (by decide)).trans a.ptr)
  · exact (res.regs 14 (by decide)).trans ((back.keep 14 (by decide) (by decide)).trans (a.dest rfl))
  · exact (res.regs 15 (by decide)).trans ((back.keep 15 (by decide) (by decide)).trans (a.process rfl))

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l t n : Nat} {root ret buf asked : Word} {slot : Fin 16}
  {fd : Fin 32} {idx : Fin 128} {i : Slot} {live : Present} {d : Harness.Pipe}

structure FileReadResult (r : KernelRun) (k t : Nat) (root ret : Word) (slot : Fin 16)
    (idx : Fin 128) (i : Slot) (buf : Word) (n : Nat) : Prop where
  dest : Reached r t root ret
  rsp : reg (stage r t) 4 = reg (stage r k) 4+8
  rax : reg (stage r t) 0 = num n
  saved : ∀ j, callee j → j ≠ 4 → reg (stage r t) j = reg (stage r k) j
  quiet : QuietPipes r k t
  cursor : filePosition (r.state t).cpu.external idx = filePosition (r.state k).cpu.external idx + num n
  frame : ∀ x : Word, x.toNat < 0x629980 → ¬RangeMask (positionAddr idx) 8 x →
    (r.state t).cpu.external[x]? = (r.state k).cpu.external[x]?
  bytes : ∀ j < n, (r.state t).cpu.external[Transfer.userByte slot buf j]? =
    some (ramfsByte (r.state k).cpu.external i ((filePosition (r.state k).cpu.external idx).toNat+j))

theorem sys_read_finish (o : Ordinary r) (s : FileOutput r k l root ret slot idx i buf n live)
    (tables : LiveTables (r.state k).cpu.external) :
    FileReadResult r k (l+11) root ret slot idx i buf n := by
  have bd := ofileAddr_bounds idx
  have loc := position_val idx
  have liveAt : LiveTables (r.state l).cpu.external := by
    intro x lo hi
    rw [s.low x (by omega)]
    exact tables x lo hi
  have old : filePosition (r.state l).cpu.external idx = filePosition (r.state k).cpu.external idx := by
    apply memLoad_eq_of_bytes
    intro j hj
    exact s.low _ (by rw [Pipes.small_add (by omega)]; omega)
  obtain ⟨h,regs,f,update⟩ := sys_read_commit o s.pc s.file liveAt
  have mv := readAnswer o h
  have go : Retained r (l+2) root 0x202686 := jump8 o mv.dest 0x86 (by constructor; decide; decide; kernel_rfl) (by decide)
  have st := mv.still.trans go.still
  have frame : Pipes.Above (r.state (l+1)).cpu.external (r.state l).cpu.external (reg (stage r l) 4) := by
    intro x lo hi
    have := s.stack.cells.first.lo
    exact f.frame x (.inl hi) (by unfold RangeMask; omega)
  have ptr := (go.regs 4).trans ((mv.other 4 (by decide)).trans (regs 4))
  have back := (s.stack.keep ⟨frame.trans (.plain st.frame),ptr⟩ (by intro bad; cases bad)).read o go.dest
  have tail := st.trans back.steps
  have quiet : QuietPipes r l (l+1) := by
    refine .ofFlow f ?_
    intro e x lo _
    have := Pipes.baseVal e
    unfold RangeMask; omega
  refine ⟨back.dest,back.ptr,back.answer.trans ?_,back.saved,
    (s.quiet.trans quiet).trans (.over (.plain tail)),?_,?_,?_⟩
  · rw [go.regs,mv.val,regs,s.result]
  · exact (stillMemLoadEq tail (positionAddr idx) 64 (by omega)).trans
      (update.trans (by rw [old,s.result]))
  · intro x lo ne
    exact (tail.frame x (by omega)).trans ((f.frame x (.inl (by omega)) ne).trans (s.low x lo))
  · intro j hj
    have hi := (Transfer.userByte_bounds slot s.span hj).1
    exact (tail.high.ram _ (.inr hi)).trans
      ((f.frame _ (.inr (.inr hi)) (by unfold RangeMask; omega)).trans (s.bytes j hj))

theorem sys_read_file (o : Ordinary r)
    (s : FileEntry r k root ret false 12 slot fd idx buf asked)
    (ok : flagsWord (r.state k).cpu.external idx &&& 3 ≠ 1)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Transfer.CopyContext r k root slot live buf (amount asked))
    (area : Pipes.Area (r.state k).cpu.external d)
    (res : Resident (r.state k).cpu.external)
    (pages : ReadPool (r.state k).cpu.external) (inv : RamfsInvariants (r.state k).cpu.external) :
    ∃ t, FileReadResult r k t root ret slot idx i buf
      (requestedRead (r.state k).cpu.external idx i (amount asked)) ∧
      (Pipes.Frames r k 0 → Pipes.Waits r k 0 (t-k)) := by
  have checked : ∃ l, ReadInput r k l root ret slot idx buf (amount asked) := by
    by_cases zero : amount asked = 0
    · exact ⟨_,sys_read_input_zero o s ok zero⟩
    exact ⟨_,sys_read_input o s ok (Nat.pos_of_ne_zero zero) ctx⟩
  obtain ⟨l,input⟩ := checked
  have a := sys_read_call o input s.tables which
  obtain ⟨u,filled⟩ := sys_read_buffer o a ctx area (amount_bound asked) res pages inv
  obtain ⟨v,copied⟩ := sys_read_output o filled
  have result := sys_read_finish o copied s.tables
  exact ⟨_,result,result.quiet.waits⟩

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l n : Nat} {root sp buf : Word} {slot : Fin 16}
  {live : Present} {d : Harness.Pipe}

private theorem fromEmpty (o : Ordinary r)
    (a : AtCall r k root 0x205970 0x2027f9 sp (Roles.procAddr slot) 0x629980 buf (num 0))
    (room : Space (r.state k).cpu.external sp 11) :
    ∃ t, Pipes.Back r k t root 0x2027f9 sp ∧ reg (stage r t) 0 = 0 ∧
      Direct.Moved r k t (Transfer.userByte slot buf) Pipes.scratch 0 (StackPart sp) := by
  obtain ⟨back,zero,fl⟩ := Transfer.emptyProcedure (d := false) (hub := 0x629980) (buf := buf)
    o a (by decide) room
  exact ⟨_,back,zero,fl.allow (fun _ hx => .inl hx),fun _ hj => False.elim (by omega)⟩

variable {ret asked : Word} {idx : Fin 128} {fd : Fin 32}

theorem sys_write_input_zero (o : Ordinary r)
    (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0) (zero : amount asked = 0) :
    ∃ n, WriteInput r k n root ret slot idx buf (amount asked) := by
  have a := fileWriteCall (depth:=17) o s ok
  rw [zero] at a ⊢
  obtain ⟨l,bk,ax,mv⟩ := fromEmpty (slot:=slot) (buf:=buf) o a.seen (a.room.limit (by decide))
  have res := afterCheck true o bk.dest
  rw [ite_eq_left ax] at res
  have fl : Flow r (k+30) l (StackPart (reg (stage r (k+27)) 4-8)) := by
    refine mv.flow.allow ?_
    rintro x (stack | ⟨j,hj,_⟩)
    · exact stack
    · omega
  have all := (a.over.trans (Transfer.stackStatic fl)).trans (.plain res.still)
  have bound := a.seen.cell.hi
  have high := res.still.high.trans ((Transfer.stackHigh fl (by omega)).trans a.high)
  have eq : k+(l+4-k) = l+4 := by have := all.order; omega
  refine ⟨l+4-k,?_⟩
  constructor <;> try rw [eq]
  · exact res.dest
  · exact checkRestore (a.resume _ bk) res
  · rw [res.regs 3 (by decide),bk.keep 3 (by decide) (by decide),a.count]
  · rw [res.regs 14 (by decide),bk.keep 14 (by decide) (by decide)]; exact a.ptr
  · intro j hj; omega
  · exact fun x hx => all.frame x (by omega)
  · exact high.ram
  · exact high.fixed
  · rw [res.regs 4 (by decide),bk.ptr,BitVec.sub_add_cancel]
    have mem := fun x (c : Cell (r.state (k+30)).cpu.external x) =>
      (fl.cell c).transport res.still.frame
    exact ⟨mem _ a.seen.cell,a.room.move mem⟩
  · exact (QuietPipes.over all).waits

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t n : Nat} {root ret : Word} {idx : Fin 128}

private theorem writeTest (o : Ordinary r) (h : Reached r l root 0x20283e) :
    Retained r l root 0x202841 ∧
    cc (stage r (l+1)) 14 = decide ((reg (stage r l) 0).toInt ≤ 0) := by
  letI := binding r l
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x202841
    (test_r64_r64_effect_step 0x20283e 0x48 0xc0 (by decide) rfl)
    (test_r64_r64_effect_exact 0x20283e 0x48 0xc0 (by decide) rfl)
    h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  have hf : (testFlags (reg (stage r l) 0 &&& reg (stage r l) 0)).Allows (flags t) := e.flags
  rw [BitVec.and_self] at hf
  have z : (flags t).ZF = (reg (stage r l) 0 == 0) := hf.2.2.2.1
  have sign : (flags t).SF = (reg (stage r l) 0).msb := hf.2.2.2.2.1
  have ov : (flags t).OF = false := hf.2.2.2.2.2
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [cc,(Fetched.result step o).next o]
  change condHolds 14 (flags t) = _
  rw [condHolds_14,z,sign,ov,Bool.eq_iff_iff]
  simp only [BitVec.msb_eq_toInt,Bool.or_eq_true,beq_iff_eq,← BitVec.toInt_inj,
    show (0 : Word).toInt = (0 : Int) by rfl,bne_iff_ne,Bool.not_eq_false,decide_eq_true_eq]
  omega

theorem sys_write_finish (o : Ordinary r) (h : Reached r l root 0x20283e)
    (s : Returning r k l true ret) (file : reg (stage r l) 14 = ofileAddr idx)
    (tables : LiveTables (r.state l).cpu.external) :
    let v := reg (stage r l) 0
    ∃ t, Unwound r k t (t+4) root ret v ∧
      Flow r l (t+4) (RangeMask (positionAddr idx) 8) ∧
      filePosition (r.state (t+4)).cpu.external idx =
        (if v.toInt ≤ 0 then filePosition (r.state l).cpu.external idx
         else filePosition (r.state l).cpu.external idx + v) := by
  have ib := ofileAddr_bounds idx
  have loc := position_val idx
  obtain ⟨a,flag⟩ := writeTest o h
  have b := cond8 o a.dest 14 0x76 _ flag (by constructor; decide; decide; kernel_rfl) (by decide)
  have pre := a.still.trans b.still
  have keep (j : BitVec 5) := (b.regs j).trans (a.regs j)
  have stack := s.keep ⟨.plain pre.frame,keep 4⟩ (fun _ j _ => keep j)
  dsimp only
  by_cases bad : (reg (stage r l) 0).toInt ≤ 0
  · rw [decide_eq_true bad] at b
    have back := stack.write o b.dest
    rw [keep 0] at back
    have st := pre.trans back.steps
    rw [ite_eq_left bad]
    exact ⟨_,back,.plain st,stillMemLoadEq st (positionAddr idx) 64 (by omega)⟩
  rw [decide_eq_false bad] at b
  obtain ⟨pc,regs,f,eq⟩ := sys_write_commit o b.dest ((keep 14).trans file)
    (staticLive (Pipes.Over.plain pre).frame tables)
  have c : Retained r (l+3) root 0x2028b9 := jump8 o pc 0x70 (by constructor; decide; decide; kernel_rfl) (by decide)
  have prior := f.trans (.plain c.still)
  have keep2 (j : BitVec 5) := (c.regs j).trans (regs j)
  have next := stack.keep ⟨?_,keep2 4⟩ (fun _ j _ => keep2 j)
  · have back := next.write o c.dest
    rw [keep2 0,keep 0] at back
    rw [ite_eq_right bad]
    refine ⟨_,back,((Flow.plain pre).trans prior).trans (.plain back.steps),?_⟩
    rw [filePosition,stillMemLoadEq (c.still.trans back.steps) _ _ (by omega)]
    refine eq.trans ?_
    rw [keep 0,filePosition,stillMemLoadEq pre _ _ (by omega)]; rfl
  · intro x hx hi
    have := stack.cells.first.lo
    exact prior.frame x (.inl hi) (by unfold RangeMask; omega)

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l t n len : Nat} {root ret buf asked value : Word} {slot : Fin 16}
  {fd : Fin 32} {idx : Fin 128} {i : Slot} {live : Present} {d : Harness.Pipe}

theorem QuietPipes.extend (p : QuietPipes r (k+n) l) (w : Pipes.Waits r k 0 n) :
    Pipes.Waits r k 0 (l-k) := by
  have walk (j : Nat) (lo : n ≤ j) (hi : k+j ≤ l) : Pipes.Waits r k 0 j := by
    induction lo with
    | refl => exact w
    | @step i le ih =>
      have prev := ih (by omega)
      have q := p.steps (k+i) (Nat.add_le_add_left le k) (by omega)
      exact prev.add (.of_all prev.frames q.2) q.1
  have := p.order
  exact walk _ (by omega) (by omega)

theorem WriteInput.disk (s : WriteInput r k n root ret slot idx buf len) :
    SameDisk (r.state (k+n)).cpu.external (r.state k).cpu.external := ⟨s.lower,s.high⟩

theorem WriteInput.position (s : WriteInput r k n root ret slot idx buf len) (i : Slot) :
    writePosition (r.state (k+n)).cpu.external idx i = writePosition (r.state k).cpu.external idx i := by
  have := ofileAddr_bounds idx
  have := position_val idx
  have u : (ofileAddr idx+13).toNat = (ofileAddr idx).toNat+13 :=
    Pipes.small_add (a:=ofileAddr idx) (i:=13) (by omega)
  have := inodeAt_val i
  have := i.isLt
  have z : (inodeAt i+8).toNat = (inodeAt i).toNat+8 :=
    Pipes.small_add (a:=inodeAt i) (i:=8) (by omega)
  unfold writePosition appendByte filePosition sizeWord
  rw [s.disk.load _ 8 (by omega),s.disk.load _ 64 (by omega),s.disk.load _ 64 (by omega)]

structure WriteEntry (r : KernelRun) (k n l : Nat) (root ret : Word) (slot : Fin 16)
    (idx : Fin 128) (i : Slot) (buf : Word) (len : Nat) : Prop where
  input : WriteInput r k n root ret slot idx buf len
  call : WriteCall r (k+n) l root ret idx i len (reg (stage r (k+n)) 4)
  offset : reg (stage r l) 6 = writePosition (r.state k).cpu.external idx i
  tables : LiveTables (r.state l).cpu.external
  bytes : ∀ j < len, (r.state l).cpu.external[Pipes.scratch j]? =
    (r.state k).cpu.external[Transfer.userByte slot buf j]?
  cap : len ≤ 4096
  waits : Pipes.Frames r k 0 → Pipes.Waits r k 0 (l-k)

theorem sys_write_enter (o : Ordinary r) (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Transfer.CopyContext r k root slot live buf (amount asked))
    (area : Pipes.Area (r.state k).cpu.external d)
    (res : Resident (r.state k).cpu.external) :
    ∃ n l, WriteEntry r k n l root ret slot idx i buf (amount asked) := by
  have input : ∃ n, WriteInput r k n root ret slot idx buf (amount asked) := by
    by_cases zero : amount asked = 0
    · exact sys_write_input_zero o s ok zero
    exact ⟨_,sys_write_input o s ok (Nat.pos_of_ne_zero zero) ctx area⟩
  obtain ⟨n,a⟩ := input
  have tables : LiveTables (r.state (k+n)).cpu.external := by
    intro x lo hi; rw [a.lower x (by omega)]; exact s.tables x lo hi
  have mem : Resident (r.state (k+n)).cpu.external := by
    intro x lo hi; rw [a.lower x (by omega)]; exact res x lo hi
  have := ofileAddr_bounds idx
  have := ofile8_toNat idx
  have which' : ofileIdx (r.state (k+n)).cpu.external idx = BitVec.ofNat 32 i.val :=
    (a.disk.load (ofileAddr idx+8) 32 (by omega)).trans which
  obtain ⟨l,atCall⟩ := sys_write_call (ret:=ret) o a.dest a.ptr a.count tables mem which' (a.room.limit (by decide))
  have cap := amount_bound asked
  have loc := position_val idx
  refine ⟨n,l,a,atCall,atCall.offset.trans (a.position i),tables.flow atCall.flow,?_,cap,?_⟩
  · intro j hj
    have := Pipes.scratchVal (i:=j) (Nat.lt_of_lt_of_le hj cap)
    exact (atCall.flow.frame _ (.inl (by omega)) (by unfold StackPart RangeMask; omega)).trans (a.bytes j hj)
  · intro frames
    refine QuietPipes.extend (.ofFlow atCall.flow ?_) (a.waits frames)
    intro e x lo hi
    have := Pipes.baseVal e
    have := Pipes.baseLow e
    unfold StackPart RangeMask
    omega

structure FileWriteResult (r : KernelRun) (k t : Nat) (root ret : Word) (idx : Fin 128)
    (i : Slot) (value : Word) : Prop where
  dest : Reached r t root ret
  rsp : reg (stage r t) 4 = reg (stage r k) 4+8
  rax : reg (stage r t) 0 = value
  saved : ∀ j, callee j → j ≠ 4 → reg (stage r t) j = reg (stage r k) j
  waits : Pipes.Frames r k 0 → Pipes.Waits r k 0 (t-k)
  cursor : filePosition (r.state t).cpu.external idx =
    if value.toInt ≤ 0 then writePosition (r.state k).cpu.external idx i
    else writePosition (r.state k).cpu.external idx i + value
  frame : ∀ x : Word, x.toNat < 0x222ae0 → ¬RangeMask (positionAddr idx) 8 x →
    (r.state t).cpu.external[x]? = (r.state k).cpu.external[x]?

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l t n len : Nat} {root ret buf asked value : Word} {slot : Fin 16}
  {fd : Fin 32} {idx : Fin 128} {i : Slot} {live : Present} {d : Harness.Pipe}

theorem WriteEntry.finish (a : WriteEntry r k n l root ret slot idx i buf len) (o : Ordinary r)
    (back : SyscallResult r l t root 0x20283e (reg (stage r l) 4) value
      (WriteKernelMask (reg (stage r l) 4))) :
    ∃ u, FileWriteResult r k u root ret idx i value ∧
      Flow r t u (RangeMask (positionAddr idx) 8) := by
  have mem := a.call.entry.stack.words.first.toCell
  have lo := mem.lo
  have hi := mem.hi
  have restore : Pipes.Back r l t root 0x20283e (reg (stage r l) 4) := by
    refine ⟨back.dest,back.rsp,back.callee,?_⟩
    intro x low high
    rw [stepUp mem] at low
    exact back.flow.frame x (.inl high) (by unfold WriteKernelMask StackPart RamfsBytes; omega)
  rw [a.call.stack] at restore
  have stack := a.call.resume k t a.input.stack restore
  have bd := ofileAddr_bounds idx
  have loc := position_val idx
  have old : filePosition (r.state t).cpu.external idx = writePosition (r.state k).cpu.external idx i := by
    refine (flowMemLoadEq back.flow (positionAddr idx) 64 (by omega) ?_).trans
      (a.call.cursor.trans (a.input.position i))
    intro j hj
    have := Pipes.small_add (a:=positionAddr idx) (i:=j) (by omega)
    unfold WriteKernelMask StackPart RamfsBytes; omega
  obtain ⟨u,exit,tail,eq⟩ := sys_write_finish o back.dest stack
    ((back.callee 14 (by decide) (by decide)).trans a.call.file) (a.tables.flow back.flow)
  rw [back.rax] at exit
  rw [back.rax,old] at eq
  refine ⟨_,⟨exit.dest,exit.ptr,exit.answer,exit.saved,?_,eq,?_⟩,tail⟩
  · intro frames
    have quiet : QuietPipes r l (u+4) := by
      refine (QuietPipes.ofFlow back.flow ?_).trans (.ofFlow tail ?_)
      · intro e x _ hx
        have v := Pipes.baseVal e
        have b := (Pipes.index e).isLt
        have := Pipes.baseLow e
        unfold WriteKernelMask StackPart RamfsBytes; omega
      · intro e x hx _
        have := Pipes.baseVal e
        unfold RangeMask; omega
    have le := a.call.flow.order
    have eq : k+(l-k) = l := by omega
    exact QuietPipes.extend (l:=u+4) (k:=k) (n:=l-k) (by rw [eq]; exact quiet) (a.waits frames)
  · intro x hx away
    rw [tail.frame x (.inl (by omega)) away,
      back.flow.frame x (.inl (by omega)) (by unfold WriteKernelMask StackPart RamfsBytes; omega),
      a.call.flow.frame x (.inl (by omega)) (by
        rintro (hit|hit)
        · have := hit.1; omega
        · exact away hit)]
    exact a.input.lower _ (by omega)

theorem sys_write_file_short (o : Ordinary r) (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Transfer.CopyContext r k root slot live buf (amount asked))
    (area : Pipes.Area (r.state k).cpu.external d)
    (res : Resident (r.state k).cpu.external)
    (stop : amount asked = 0 ∨
      tooLarge (writePosition (r.state k).cpu.external idx i) (num (amount asked))) :
    ∃ t, FileWriteResult r k t root ret idx i (if amount asked = 0 then 0 else noSpace) := by
  obtain ⟨n,l,a⟩ := sys_write_enter o s ok which ctx area res
  by_cases zero : amount asked = 0
  · have done := ramfs_write_kernel_zero o a.call.entry (by rw [a.call.count,zero]; rfl)
    obtain ⟨t,final,_⟩ := a.finish o (value:=0) ⟨done.dest,done.rsp,done.rax,done.callee,
      done.flow.allow (fun _ hx => .inl hx)⟩
    rw [ite_eq_left zero]
    exact ⟨t,final⟩
  have nz : num (amount asked) ≠ 0 := by
    intro eq
    have bound := amount_bound asked
    have val := congrArg BitVec.toNat eq
    rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at val
    exact zero val
  obtain ⟨u,done⟩ := ramfs_write_kernel_oversize o a.call.entry a.offset a.call.count nz
    (stop.resolve_left zero)
  obtain ⟨t,final,_⟩ := a.finish o (value:=noSpace) ⟨done.dest,done.rsp,done.rax,done.callee,
    done.flow.allow (fun _ hx => .inl hx)⟩
  rw [ite_eq_right zero]
  exact ⟨t,final⟩

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t n : Nat} {root ret buf : Word} {slot : Fin 16}
  {fd : Fin 32} {idx : Fin 128}
private theorem statCl (o : Ordinary r) (h : Reached r k root 0x202c47) :
    Changed r k root 0x202c49 1 (mergeGPR 8 1 (reg (stage r k) 1)) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨_,step,e⟩ := plain h 0x202c49
    (mov_r8_imm8_effect_step 0x202c47 0xb1 (by decide) 1)
    (mov_r8_imm8_effect_exact 0x202c47 0xb1 (by decide) 1) h.pc (by constructor; decide; decide; kernel_rfl) rfl rfl
  exact Fetched.change step o e.writes fun j ne =>
    e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.rip]; simp; exact ne) rfl

theorem sys_fstat_lookup (o : Ordinary r) (h : Reached r k root 0x202c10)
    (live : LiveTables (r.state k).cpu.external)
    (handle : fdOfile (r.state k).cpu.external slot fd = idx.val+1)
    (proc : reg (stage r k) 7 = Roles.procAddr slot) (arg : reg (stage r k) 6 = num fd.val) :
    Reached r (k+14) root 0x202c4f ∧ Still r k (k+14) ∧ reg (stage r (k+14)) 14 = ofileAddr idx ∧
    (∀ j, j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 14 → reg (stage r (k+14)) j = reg (stage r k) j) := by
  have pre : Changed r k root 0x202c17 0 0xfffffffffffffff7 :=
    Trap.mov64Imm32Step o h 0x48 0xc0 (by decide) rfl rfl 0xfffffff7 (by constructor; decide; decide; kernel_rfl)
  obtain ⟨a,fl⟩ := compareFd o pre.dest (by constructor; decide; decide; kernel_rfl)
  have sm : cc (stage r (k+2)) 7 = false := by
    rw [cc,fl,pre.other 6 (by decide),arg,cmpSpec_ja]
    have hf := fd.isLt
    rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact decide_eq_false (by change ¬ 31 < fd.val; omega)
  have b := cond8 o a.dest 7 0x14 false sm (by constructor; decide; decide; kernel_rfl) (by decide)
  have bounds := fdAddr_bounds slot fd
  have front := (pre.still.trans a.still).trans b.still
  have c := movzwlStep o b.dest 1 (.sib 7 (some 6) 2 (.d32 0x308)) (by decide) rfl rfl
    (by constructor; decide; decide; kernel_rfl) (a:=fdAddr slot fd)
    (by change reg (stage r (k+3)) 7 + (reg (stage r (k+3)) 6 <<< 2) + 0x308 = _
        rw [b.regs,a.regs,pre.other 7 (by decide),proc,b.regs,a.regs,pre.other 6 (by decide),arg,fd_sib_addr])
    ((live.flow (P:=fun _ => False) (.plain front)).backed (by omega) (by omega))
  have ord : reg (stage r (k+4)) 1 = num (idx.val+1) := c.val.trans (by
    rw [stillMemLoadEq front _ _ (by omega),fdNumber handle])
  have f : Changed r (k+4) root 0x202c2b 2
      ((leaSpec 32 (reg (stage r (k+4)) 1 + (0xffffff7f#32).signExtend 64)).setWidth 64) :=
    lea32Step o c.dest 2 (.base 1 (.d32 0xffffff7f)) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
  obtain ⟨g,test⟩ := cmp16Imm8Step o f.dest 0xfa 0x80 rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨valid,dec,_⟩ := validMark idx
  have inRange : cc (stage r (k+6)) 3 = true := by
    rw [cc,test]
    change condHolds 3 (cmpSpec ((reg (stage r (k+5)) 2).setWidth 16) 0xff80) = _
    rw [f.val,ord]; exact valid
  have z := cond8 o g.dest 3 8 true inRange (by constructor; decide; decide; kernel_rfl) (by decide)
  obtain ⟨u0,_⟩ := dec32Step o z.dest 0xc9 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have u : Changed r (k+7) root 0x202c3b 1 ((lo (stage r (k+7)) 1 - 1).setWidth 64) := u0
  have index : reg (stage r (k+8)) 1 = num idx.val := by
    rw [u.val,lo,z.regs,g.regs,f.other 1 (by decide),ord,dec]
  have v : Changed r (k+8) root 0x202c3f 0 (reg (stage r (k+8)) 1 +
      (reg (stage r (k+8)) 1 <<< 1) + 0) :=
    lea64Step o u.dest 0x48 (by decide) 0 (.sib 1 (some 1) 1 .none) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have w : Changed r (k+9) root 0x202c47 14 ((reg (stage r (k+9)) 0 <<< 3)+0x211d60) :=
    lea64Step o v.dest 0x4c (by decide) 6 (.abs (some 0) 3 0x211d60) (by decide) rfl rfl
      (by constructor; decide; decide; kernel_rfl)
  have y := statCl o w.dest
  have e : Changed r (k+11) root 0x202c4b 0 0 :=
    xor32SelfStep o y.dest 0xc0 rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨d,tf⟩ := test8SelfStep o e.dest 0xc9 rfl (by decide) (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have flag : cc (stage r (k+13)) 4 = false := by
    change cc _ 4 = decide ((reg (stage r (k+12)) 1).setWidth 8 = 0) at tf
    rw [tf,e.other 1 (by decide),y.val,setWidth_mergeGPR8]; rfl
  have jmp := cond8 o d.dest 4 0x5d false flag (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨jmp.dest,front.trans ((c.still.trans f.still).trans ((g.still.trans z.still).trans
    ((u.still.trans v.still).trans (w.still.trans (y.still.trans
    (e.still.trans (d.still.trans jmp.still))))))),?_,?_⟩
  · rw [jmp.regs,d.regs,e.other 14 (by decide),y.other 14 (by decide),w.val,v.val,index,ofile_index_addr]
  · intro j n0 n1 n2 n14
    rw [jmp.regs,d.regs,e.other j n0,y.other j n1,w.other j n14,v.other j n0,u.other j n1,
      z.regs,g.regs,f.other j n2,c.other j n1,b.regs,a.regs,pre.other j n0]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t n : Nat} {root ret buf x y : Word} {slot : Fin 16}
  {fd : Fin 32} {idx : Fin 128} {m : Ram}

def statWords (r : KernelRun) (k : Nat) (ret : Word) :=
  [reg (stage r k) 3,reg (stage r k) 14,reg (stage r k) 15,reg (stage r k) 5,ret]

def stBase (r : KernelRun) (k : Nat) := reg (stage r (k+5)) 4
def stBuf (r : KernelRun) (k : Nat) := stBase r k-8-8-8-8
def stSp (r : KernelRun) (k : Nat) := stBuf r k-8

structure StatSaved (r : KernelRun) (k : Nat) (root ret : Word) : Prop where
  pc : Reached r (k+7) root 0x202c10
  stack : Stack r (k+5) 17 (statWords r k ret)
  pos : stBase r k = reg (stage r k) 4-32
  flow : Flow r k (k+5) (StackPart (reg (stage r k) 4))
  st : Still r (k+5) (k+7)
  ptr : reg (stage r (k+7)) 4 = stSp r k
  bp : reg (stage r (k+7)) 5 + (0xc8#8).signExtend 64 = stBuf r k
  arg : reg (stage r (k+7)) 3 = reg (stage r k) 2
  keep : ∀ j, j ≠ 3 → j ≠ 4 → j ≠ 5 → reg (stage r (k+7)) j = reg (stage r k) j
  low : ret.toNat < 2^32

theorem sys_fstat_save (o : Ordinary r) (a : Entering r k root 0x202c00 ret 21) :
    StatSaved r k root ret := by
  have s0 := a.stack
  have h0 : Pushed r k root 0x202c01 (reg (stage r k) 4 - 8) (reg (stage r k) 5) :=
    push o a.dest rfl s0.free.fst 0x55 (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s1 := s0.push h0
  have h1 : Changed r (k+1) root 0x202c04 5 (reg (stage r (k+1)) 4) :=
    mov64RRStep o h0.dest 0x48 0xe5 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have s2 := s1.still h1.still (h1.other 4 (by decide))
  have h2 : Pushed r (k+2) root 0x202c06 (reg (stage r (k+2)) 4 - 8) (reg (stage r (k+2)) 15) :=
    pushHi o h1.dest rfl s2.free.fst 0x57 (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s3 := s2.push h2
  rw [h1.other 15 (by decide),h0.regs 15 (by decide)] at s3
  have h3 : Pushed r (k+3) root 0x202c08 (reg (stage r (k+3)) 4 - 8) (reg (stage r (k+3)) 14) :=
    pushHi o h2.dest rfl s3.free.fst 0x56 (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s4 := s3.push h3
  rw [h2.regs 14 (by decide),h1.other 14 (by decide),h0.regs 14 (by decide)] at s4
  have h4 : Pushed r (k+4) root 0x202c09 (reg (stage r (k+4)) 4 - 8) (reg (stage r (k+4)) 3) :=
    push o h3.dest rfl s4.free.fst 0x53 (by unfold PushOpcode; decide) (by constructor; decide; decide; kernel_rfl)
  have s5 := s4.push h4
  rw [h3.regs 3 (by decide),h2.regs 3 (by decide),h1.other 3 (by decide),h0.regs 3 (by decide)] at s5
  have pos : stBase r k = reg (stage r k) 4-32 := by
    rw [stBase,h4.ptr,h3.ptr,h2.ptr,h1.other 4 (by decide),h0.ptr]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  have b : Changed r (k+5) root 0x202c0d 4 (reg (stage r (k+5)) 4-40) :=
    subStack o h4.dest 40 (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+6) root 0x202c10 3 (reg (stage r (k+6)) 2) :=
    mov64RRStep o b.dest 0x48 0xd3 (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have keep (j : BitVec 5) (j4 : j ≠ 4) (j5 : j ≠ 5) : reg (stage r (k+6)) j = reg (stage r k) j := by
    rw [b.other j j4,h4.regs j j4,h3.regs j j4,h2.regs j j4,h1.other j j5,h0.regs j j4]
  refine ⟨c.dest,s5,pos,?_,b.still.trans c.still,?_,?_,c.val.trans (keep 2 (by decide) (by decide)),
    fun j j3 j4 j5 => (c.other j j3).trans (keep j j4 j5),a.low⟩
  · have t0 := pushFlow h0 (Nat.le_refl _)
    have l2 : (reg (stage r (k+2)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
      rw [h1.other 4 (by decide),h0.ptr]; exact sub8_le h0.entry (Nat.le_refl _)
    have l3 : (reg (stage r (k+3)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
      rw [h2.ptr]; exact sub8_le h2.entry l2
    have l4 : (reg (stage r (k+4)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
      rw [h3.ptr]; exact sub8_le h3.entry l3
    exact (((t0.trans (.plain h1.still)).trans (pushFlow h2 l2)).trans
      (pushFlow h3 l3)).trans (pushFlow h4 l4)
  · rw [c.other 4 (by decide),b.val,stSp,stBuf,stBase]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r (k+5)) 4 + ·) (by decide)
  · rw [c.other 5 (by decide),b.other 5 (by decide),h4.regs 5 (by decide),h3.regs 5 (by decide),
      h2.regs 5 (by decide),h1.val,h0.ptr,stBuf,pos]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)

private theorem cellByte (h : Cell m x) (lo : x.toNat ≤ y.toNat) (hi : y.toNat < x.toNat+8) :
    (m[y]?).isSome := by
  have top := h.hi
  have eq : x+num (y.toNat-x.toNat) = y := by
    apply BitVec.eq_of_toNat_eq
    rw [num,Pipes.small_add (by omega)]; omega
  exact eq ▸ h.live (y.toNat-x.toNat) (by omega)

theorem StatSaved.space (s : StatSaved r k root ret) :
    Space (r.state (k+5)).cpu.external (stSp r k) 12 ∧
    (stBuf r k).toNat+32 = (stBase r k).toNat ∧
    (stSp r k).toNat+8 = (stBuf r k).toNat ∧
    Clearable (r.state (k+5)).cpu.external (stBuf r k) 32 := by
  let sp := stBase r k
  have free : Space (r.state (k+5)).cpu.external sp 17 := s.stack.free
  have a := free.fst
  have b := free.rest.fst
  have c := free.rest.rest.fst
  have d := free.rest.rest.rest.fst
  have loc1 := Direct.stackBelow a
  have loc2 := Direct.stackBelow b
  have loc3 := Direct.stackBelow c
  have loc4 := Direct.stackBelow d
  have hi := a.hi
  have lo := d.lo
  have eq : (stBuf r k).toNat+32 = (stBase r k).toNat := by
    change (sp-8-8-8-8).toNat+32 = sp.toNat; omega
  refine ⟨free.rest.rest.rest.rest.rest,eq,Direct.stackBelow free.rest.rest.rest.rest.fst,?_⟩
  change Clearable _ (sp-8-8-8-8) 32
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  have loc : (sp-8-8-8-8+num j).toNat = (sp-8-8-8-8).toNat+j := Pipes.small_add (by omega)
  by_cases lt : j < 8
  · exact cellByte d (by omega) (by omega)
  by_cases lt : j < 16
  · exact cellByte c (by omega) (by omega)
  by_cases lt : j < 24
  · exact cellByte b (by omega) (by omega)
  exact cellByte a (by omega) (by omega)

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret buf : Word} {slot : Fin 16}
  {fd : Fin 32} {idx : Fin 128}

structure StatReady (r : KernelRun) (k l : Nat) (root ret : Word) (slot : Fin 16)
    (idx : Fin 128) (buf : Word) : Prop where
  saved : StatSaved r k root ret
  pc : Reached r l root 0x202c62
  flow : Flow r (k+5) l (StackPart (stBase r k))
  ptr : reg (stage r l) 4 = stSp r k
  bp : reg (stage r l) 5 + (0xc8#8).signExtend 64 = stBuf r k
  proc : reg (stage r l) 15 = Roles.procAddr slot
  file : reg (stage r l) 14 = ofileAddr idx
  arg : reg (stage r l) 3 = buf
  upper : ∀ j, j=12 ∨ j=13 → reg (stage r l) j = reg (stage r k) j
  cleared : ∀ j < 32, (r.state l).cpu.external[stBuf r k+num j]? = some 0

theorem sys_fstat_clear (o : Ordinary r) (a : Entering r k root 0x202c00 ret 21)
    (tables : LiveTables (r.state k).cpu.external)
    (handle : fdOfile (r.state k).cpu.external slot fd = idx.val+1)
    (proc : reg (stage r k) 7 = Roles.procAddr slot) (arg : reg (stage r k) 6 = num fd.val)
    (dest : reg (stage r k) 2 = buf) :
    ∃ l, StatReady r k l root ret slot idx buf := by
  have s := sys_fstat_save o a
  have init := s.flow.trans (.plain s.st)
  obtain ⟨pc,st,file,keep⟩ := sys_fstat_lookup o s.pc (tables.flow init)
    ((fdReadPreserved_stack init slot fd).1.trans handle)
    ((s.keep 7 (by decide) (by decide) (by decide)).trans proc)
    ((s.keep 6 (by decide) (by decide) (by decide)).trans arg)
  have b : Changed r (k+21) root 0x202c52 15 (reg (stage r (k+21)) 7) :=
    mov64RRStep o pc 0x49 0xff (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (k+22) root 0x202c56 7 (reg (stage r (k+22)) 5 + (0xc8#8).signExtend 64) :=
    lea64Step o b.dest 0x48 (by decide) 7 (.base 5 (.d8 0xc8)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have d : Changed r (k+23) root 0x202c5b 2 32 :=
    mov32Imm32Step o c.dest 0xba (by unfold MovImmOpcode; decide) 32 (by constructor; decide; decide; kernel_rfl)
  have e : Changed r (k+24) root 0x202c5d 6 0 := xor32SelfStep o d.dest 0xf6 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have first := ((((s.st.trans st).trans b.still).trans c.still).trans d.still).trans e.still
  obtain ⟨space,eq,eq',clear⟩ := s.space
  have room := space.move (mem':=(r.state (k+25)).cpu.external) (fun _ x => x.transport first.frame)
  have ptr : reg (stage r (k+25)) 4 = stSp r k := by
    rw [e.other 4 (by decide),d.other 4 (by decide),c.other 4 (by decide),b.other 4 (by decide),
      keep 4 (by decide) (by decide) (by decide) (by decide),s.ptr]
  have push : Pushed r (k+25) root 0x206ef0 (stSp r k-8) 0x202c62 :=
    call o e.dest (by rw [ptr]) room.fst 0x428e (by constructor; decide; decide; kernel_rfl) (by decide)
  have top := sub8Bound room.fst
  have ent : Entering r (k+26) root 0x206ef0 0x202c62 1 :=
    ⟨push.dest,.start (by rw [push.ptr]; exact (room.rest.limit (depth:=1) (by decide)).move fun _ x => push.keep x)
      (by rw [push.ptr]; exact ⟨push.keep push.entry,push.top⟩),by decide⟩
  have pre : Flow r (k+5) (k+26) (StackPart (stSp r k)) :=
    (Flow.plain first).trans (.push push top)
  have addr : reg (stage r (k+26)) 7 = stBuf r k := by
    rw [push.regs 7 (by decide),e.other 7 (by decide),d.other 7 (by decide),c.val,b.other 5 (by decide),
      keep 5 (by decide) (by decide) (by decide) (by decide),s.bp]
  obtain ⟨l,res,zero⟩ := memset_zero o ent (clear.flow pre) (by decide) addr
    (by rw [push.regs 6 (by decide),e.val]; rfl)
    (by rw [push.regs 2 (by decide),e.other 2 (by decide),d.val]; rfl)
    (.inr (by rw [push.ptr]; omega))
  have rest := res.flow
  rw [push.ptr] at rest
  have prev (j : BitVec 5) (cj : callee j) (ne : j ≠ 4) (ne₁ : j ≠ 15) :
      reg (stage r l) j = reg (stage r (k+21)) j := by
    have good : j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 2 := by
      exact (by decide : ∀ j, callee j → j ≠ 6 ∧ j ≠ 7 ∧ j ≠ 2) j cj
    rw [res.callee j cj ne,push.regs j ne,e.other j good.1,d.other j good.2.2,
      c.other j good.2.1,b.other j ne₁]
  refine ⟨l,s,res.dest,?_,?_,?_,?_,(prev 14 (by decide) (by decide) (by decide)).trans file,
    ?_,?_,zero⟩
  · have lower := room.fst.lo
    refine (pre.allow (fun _ hx => ⟨hx.1,by have := hx.2; omega⟩)).trans (rest.allow ?_)
    rintro x (h|h)
    · exact ⟨h.1,by have := h.2; omega⟩
    · have := h.1; have := h.2; constructor <;> omega
  · rw [res.rsp,push.ptr,BitVec.sub_add_cancel]
  · rw [prev 5 (by decide) (by decide) (by decide),
      keep 5 (by decide) (by decide) (by decide) (by decide),s.bp]
  · rw [res.callee 15 (by decide) (by decide),push.regs 15 (by decide),e.other 15 (by decide),
      d.other 15 (by decide),c.other 15 (by decide),b.val,keep 7 (by decide) (by decide) (by decide)
        (by decide),s.keep 7 (by decide) (by decide) (by decide),proc]
  · rw [prev 3 (by decide) (by decide) (by decide),
      keep 3 (by decide) (by decide) (by decide) (by decide),s.arg,dest]
  · intro j hj
    rcases hj with rfl|rfl <;> rw [prev _ (by decide) (by decide) (by decide),
      keep _ (by decide) (by decide) (by decide) (by decide),s.keep _ (by decide) (by decide) (by decide)]

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret buf : Word} {slot : Fin 16}
  {idx : Fin 128} {P : Word → Prop}

theorem StatSaved.bound (s : StatSaved r k root ret) :
    (stBase r k).toNat ≤ (reg (stage r k) 4).toNat := by
  have hi : (stBase r k).toNat + 8 ≤ 0x1600000 := s.stack.words.first.hi
  have lo : 0x1200000 ≤ (stBase r k).toNat := s.stack.words.first.lo
  rw [s.pos,BitVec.toNat_sub] at hi lo ⊢
  simp only [show (32 : Word).toNat = 32 from rfl] at hi lo ⊢
  omega

theorem StatReady.full (s : StatReady r k l root ret slot idx buf) :
    Flow r k l (StackPart (reg (stage r k) 4)) :=
  s.saved.flow.trans (s.flow.allow fun _ h => ⟨h.1,Nat.lt_of_lt_of_le h.2 s.saved.bound⟩)

theorem StatReady.buffer (s : StatReady r k l root ret slot idx buf) :
    StatBuffer (r.state l).cpu.external (stBuf r k) (stSp r k-8) := by
  obtain ⟨room,_,eq,clear⟩ := s.saved.space
  have lo := room.fst.lo
  have top := sub8Bound room.fst
  have hi := clear.hi
  refine ⟨by omega,hi,.inr (by omega),?_⟩
  rintro x ⟨low,hx⟩
  have pos : stBuf r k+num (x.toNat-(stBuf r k).toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [num,Pipes.small_add (by omega)]; omega
  have mem := s.cleared (x.toNat-(stBuf r k).toNat) (by omega)
  rw [pos] at mem
  rw [mem]; rfl

theorem StatSaved.finish (s : StatSaved r k root ret) (o : Ordinary r)
    (pc : Reached r l root 0x202cac) (ptr : reg (stage r l) 4 = stSp r k)
    (saved : ∀ j, j=12 ∨ j=13 → reg (stage r l) j = reg (stage r k) j)
    (fl : Flow r (k+5) l (fun x => StackPart (stBase r k) x ∨ P x))
    (away : ∀ x, P x → 0x1600000 ≤ x.toNat) :
    SyscallResult r k (l+6) root ret (reg (stage r k) 4) (reg (stage r l) 0)
      (fun x => StackPart (reg (stage r k) 4) x ∨ P x) ∧ Still r l (l+6) := by
  have a : Changed r l root 0x202cb0 4 (reg (stage r l) 4 + 40) :=
    add64Imm8Step o pc 0x48 0xc4 40 (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have pos : reg (stage r (l+1)) 4 = stBase r k := by
    rw [a.val,ptr,stSp,stBuf]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    exact (congrArg (stBase r k + ·) (show -(8 : Word)+(-8+(-8+(-8+(-8+40)))) = 0 by decide)).trans
      (BitVec.add_zero _)
  have body := fl.trans (.plain a.still)
  have above : Pipes.Above (r.state (l+1)).cpu.external (r.state (k+5)).cpu.external (stBase r k) := by
    intro x lo hi
    apply body.frame x (.inl hi)
    rintro (bad|bad)
    · exact Nat.not_lt_of_ge lo bad.2
    · exact Nat.not_lt_of_ge (away x bad) hi
  have w := s.stack.words.above above
  unfold statWords at w
  have b := pop o a.dest pos w.first 0x5b (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have wc := w.shift b.below
  have c := popHi o b.dest b.ptr wc.first 0x5e (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have wd := wc.shift c.below
  have d := popHi o c.dest c.ptr wd.first 0x5f (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have we := wd.shift d.below
  have e := pop o d.dest d.ptr we.first 0x5d (by unfold PopOpcode; decide) (by decide) (by constructor; decide; decide; kernel_rfl)
  have wf := we.shift e.below
  have f := leave o e.dest e.ptr wf.first s.low (by constructor; decide; decide; kernel_rfl)
  have last := (((b.still.trans c.still).trans d.still).trans e.still).trans f.still
  refine ⟨⟨f.dest,?_,?_,?_,?_⟩,a.still.trans last⟩
  · rw [f.val,s.pos,BitVec.sub_eq_add_neg]
    simp only [BitVec.add_assoc]
    exact congrArg (reg (stage r k) 4 + ·) (by decide)
  · rw [f.other 0 (by decide),e.regs 0 (by decide) (by decide),d.regs 0 (by decide) (by decide),
      c.regs 0 (by decide) (by decide),b.regs 0 (by decide) (by decide),a.other 0 (by decide)]
  · intro j good ne
    have split : ∀ j : BitVec 5, callee j → j ≠ 4 →
        j = 3 ∨ j = 5 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by decide +kernel
    rw [f.other j ne]
    rcases split j good ne with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [e.regs 3 (by decide) (by decide),d.regs 3 (by decide) (by decide),
        c.regs 3 (by decide) (by decide)]; exact b.val
    · exact e.val
    · rw [e.regs 12 (by decide) (by decide),d.regs 12 (by decide) (by decide),
        c.regs 12 (by decide) (by decide),b.regs 12 (by decide) (by decide),
        a.other 12 (by decide),saved 12 (.inl rfl)]
    · rw [e.regs 13 (by decide) (by decide),d.regs 13 (by decide) (by decide),
        c.regs 13 (by decide) (by decide),b.regs 13 (by decide) (by decide),
        a.other 13 (by decide),saved 13 (.inr rfl)]
    · rw [e.regs 14 (by decide) (by decide),d.regs 14 (by decide) (by decide)]; exact c.val
    · rw [e.regs 15 (by decide) (by decide)]; exact d.val
  · refine ((s.flow.allow fun _ hx => .inl hx).trans (body.allow ?_)).trans (.plain last)
    rintro x (h|h)
    · exact .inl ⟨h.1,Nat.lt_of_lt_of_le h.2 s.bound⟩
    · exact .inr h

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret buf st sp : Word} {slot : Fin 16}
  {idx : Fin 128} {i : Slot} {m : Ram}

structure PipeRecord (m m' : Ram) (st : Word) (slot : Fin 16) : Prop where
  dev : memLoad m' st 64 = 1
  ino : memLoad m' (st+8) 64 = 0
  kind : memLoad m' (st+16) 32 = 0x1180
  uid : memLoad m' (st+20) 32 = memLoad m (Roles.procAddr slot+700) 32
  size : memLoad m' (st+24) 64 = 0

private theorem zeroStatWord (clear : ∀ j < 32, m[st+num j]? = some 0)
    (off : Nat) (bound : off+8 ≤ 32) : memLoad m (st+num off) 64 = 0 := by
  refine (memLoad_eq_of_bytes m (memStore m (st+num off) (0#64)) _ 64 ?_).trans
    (memLoad_memStore m _ (by decide) (by decide) _)
  intro j hj
  rw [memStore_getElem?_self m _ (0#64) (by decide) j hj]
  have zb : storedByte (0#64) j = 0 :=
    (by decide +kernel : ∀ j : Fin 8, storedByte (0#64) j.val = 0) ⟨j,hj⟩
  change m[st+num off+num j]? = some _
  rw [BitVec.add_assoc,num_add,zb]
  exact clear _ (by omega)

theorem sys_fstat_pipe (o : Ordinary r) (h : Reached r k root 0x202c62)
    (tables : LiveTables (r.state k).cpu.external)
    (ptr : reg (stage r k) 14 = ofileAddr idx)
    (kind : ofileKind (r.state k).cpu.external idx = 3 ∨ ofileKind (r.state k).cpu.external idx = 4)
    (proc : reg (stage r k) 15 = Roles.procAddr slot)
    (bp : reg (stage r k) 5 + (0xc8#8).signExtend 64 = st)
    (area : StatBuffer (r.state k).cpu.external st sp)
    (clear : ∀ j < 32, (r.state k).cpu.external[st+num j]? = some 0) :
    Reached r (k+9) root 0x202c9b ∧ reg (stage r (k+9)) 7 = Roles.procAddr slot ∧
    (∀ j, j ≠ 0 → j ≠ 7 → reg (stage r (k+9)) j = reg (stage r k) j) ∧
    Flow r k (k+9) (StatArea st) ∧
    PipeRecord (r.state k).cpu.external (r.state (k+9)).cpu.external st slot := by
  have ib := ofileAddr_bounds idx
  have z4 := ofile4_toNat idx
  have a : Changed r k root 0x202c66 0
      (num (ramReadU32 (r.state k).cpu.external (ofileAddr idx+4)).toNat) :=
    loadField o h 0 (.base 14 (.d8 4)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r k) 14 + 4 = _; rw [ptr]) (tables.backed (by omega) (by omega))
  have val : lo (stage r (k+1)) 0 = ofileKind (r.state k).cpu.external idx := by
    rw [lo,a.val,num_word_eq_memLoad32,lo_of_setWidth64]; rfl
  obtain ⟨b,_⟩ := dec32Step o a.dest 0xc8 rfl rfl (by constructor; decide; decide; kernel_rfl)
  obtain ⟨c,fc⟩ := cmpKind o b.dest 0xf8 1 rfl rfl (by constructor; decide; decide; kernel_rfl)
  have ok : cc (stage r (k+3)) 7 = true := by
    have eb : reg (stage r (k+2)) 0 = (lo (stage r (k+1)) 0 - 1).setWidth 64 := b.val
    rw [cc,fc]
    change condHolds 7 (cmpSpec (lo (stage r (k+2)) 0) 1) = _
    rw [lo,eb,lo_of_setWidth64,val]
    rcases kind with eq|eq <;> rw [eq] <;> decide
  have d := cond8 o c.dest 7 0x12 _ ok (by constructor; decide; decide; kernel_rfl) (by decide)
  have first := ((a.still.trans b.still).trans c.still).trans d.still
  have keep (j : BitVec 5) (j0 : j ≠ 0) : reg (stage r (k+4)) j = reg (stage r k) j := by
    rw [d.regs,c.regs,b.other j j0,a.other j j0]
  have pre : Flow r k (k+4) (StatArea st) := .plain first
  have hi := area.hi
  have low := area.lo
  have z8 := Pipes.small_add (a:=st) (i:=8) (by omega)
  have z16 := Pipes.small_add (a:=st) (i:=16) (by omega)
  have z20 := Pipes.small_add (a:=st) (i:=20) (by omega)
  have z24 := Pipes.small_add (a:=st) (i:=24) (by omega)
  change (st+8).toNat = _ at z8
  change (st+16).toNat = _ at z16
  change (st+20).toNat = _ at z20
  change (st+24).toNat = _ at z24
  obtain ⟨e,re,fe,we⟩ := stat_store64Imm32Step o d.dest 0x48 (by decide)
    (.base 5 (.d8 0xc8)) (by decide) rfl rfl 1 (by constructor; decide; decide; kernel_rfl) (a:=st) (P:=StatArea st)
    (by change reg (stage r (k+4)) 5 + (0xc8#8).signExtend 64 = _; rw [keep 5 (by decide),bp])
    (area.write pre (by omega) (by omega)) (by omega) (statSpan (by omega) (by omega) hi)
  have f5 := pre.trans fe
  obtain ⟨f,rf,ff,wf⟩ := statStore32ImmStep o e (.base 5 (.d8 0xd8)) (by decide) rfl rfl
    0x1180 (by constructor; decide; decide; kernel_rfl) (a:=st+16) (P:=StatArea st)
    (by change reg (stage r (k+5)) 5 + (0xd8#8).signExtend 64 = _
        rw [re,keep 5 (by decide),← bp,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 5 + ·) (by decide))
    (area.write f5 (by omega) (by omega)) (by omega) (statSpan (by omega) (by omega) hi)
  have f6 := f5.trans ff
  have g : Changed r (k+6) root 0x202c91 7 (reg (stage r (k+6)) 15) :=
    mov64RRStep o f 0x4c 0xff (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have f7 := f6.trans (.plain g.still)
  have pb := Dispatch.procAddr_val slot
  have sl := slot.isLt
  have p700 := Pipes.small_add (a:=Roles.procAddr slot) (i:=700) (by omega)
  change (Roles.procAddr slot+700).toNat = _ at p700
  have r15 : reg (stage r (k+6)) 15 = Roles.procAddr slot := by rw [rf,re,keep 15 (by decide),proc]
  have u : Changed r (k+7) root 0x202c98 0
      (num (ramReadU32 (r.state (k+7)).cpu.external (Roles.procAddr slot+700)).toNat) :=
    loadField o g.dest 0 (.base 15 (.d32 700)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
      (by change reg (stage r (k+7)) 15 + 700 = _; rw [g.other 15 (by decide),r15])
      ((tables.flow f7).backed (by omega) (by omega))
  have uid : lo (stage r (k+8)) 0 = memLoad (r.state k).cpu.external (Roles.procAddr slot+700) 32 := by
    rw [lo,u.val,num_word_eq_memLoad32,lo_of_setWidth64]
    apply flowMemLoadEq f7 _ _ (by omega)
    intro j hj bad
    have := Pipes.small_add (a:=Roles.procAddr slot+700) (i:=j) (by omega)
    have := bad.1
    omega
  have f8 := f7.trans (.plain u.still)
  obtain ⟨v,rv,_,fv,wv⟩ := stat_store32LowStep o u.dest 0
    (.base 5 (.d8 0xdc)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl) (a:=st+20) (P:=StatArea st)
    (by change reg (stage r (k+8)) 5 + (0xdc#8).signExtend 64 = _
        rw [u.other 5 (by decide),g.other 5 (by decide),rf,re,keep 5 (by decide),← bp,BitVec.add_assoc]
        exact congrArg (reg (stage r k) 5 + ·) (by decide))
    (area.write f8 (by omega) (by omega)) (by omega) (statSpan (by omega) (by omega) hi)
  refine ⟨v,?_,?_,f8.trans fv,?_⟩
  · rw [rv,u.other 7 (by decide),g.val,r15]
  · intro j j0 j7
    rw [rv,u.other j j0,g.other j j7,rf,re,keep j j0]
  · have mid := g.still.trans u.still
    change ∀ x : Word, x.toNat < 0x1600000 → _ =
      (memStore _ (st+20) (lo (stage r (k+8)) 0))[x]? at wv
    constructor
    · rw [memLoad_after_store_disjoint _ wv (by omega) (by omega) (by omega),
        stillMemLoadEq mid _ _ (by omega),
        memLoad_after_store_disjoint _ wf (by omega) (by omega) (by omega),
        memLoad_after_store_self we (by omega) (by decide) (by decide)]
      rfl
    · rw [memLoad_after_store_disjoint _ wv (by omega) (by omega) (by omega),
        stillMemLoadEq mid _ _ (by omega),
        memLoad_after_store_disjoint _ wf (by omega) (by omega) (by omega),
        memLoad_after_store_disjoint _ we (by omega) (by omega) (by omega),
        stillMemLoadEq first _ _ (by omega)]
      exact zeroStatWord clear 8 (by decide)
    · rw [memLoad_after_store_disjoint _ wv (by omega) (by omega) (by omega),
        stillMemLoadEq mid _ _ (by omega),
        memLoad_after_store_self wf (by omega) (by decide) (by decide)]
    · exact (memLoad_after_store_self wv (by omega) (by decide) (by decide)).trans uid
    · rw [memLoad_after_store_disjoint _ wv (by omega) (by omega) (by omega),
        stillMemLoadEq mid _ _ (by omega),
        memLoad_after_store_disjoint _ wf (by omega) (by omega) (by omega),
        memLoad_after_store_disjoint _ we (by omega) (by omega) (by omega),
        stillMemLoadEq first _ _ (by omega)]
      exact zeroStatWord clear 24 (by decide)

end Ramfs

namespace Ramfs
variable {r : KernelRun} {k l t : Nat} {root ret buf : Word} {slot : Fin 16}
  {idx : Fin 128} {fd : Fin 32} {i : Slot}

def StatSource (m : Ram) (idx : Fin 128) (i : Slot) :=
  ((ofileKind m idx = 1 ∨ ofileKind m idx = 2) ∧ ofileIdx m idx = BitVec.ofNat 32 i.val) ∨
  ofileKind m idx = 3 ∨ ofileKind m idx = 4

def StatValue (m m' : Ram) (idx : Fin 128) (i : Slot) (slot : Fin 16) (st : Word) :=
  if ofileKind m idx = 1 ∨ ofileKind m idx = 2 then StatRecord m m' st i
  else PipeRecord m m' st slot

structure StatFilled (r : KernelRun) (k l : Nat) (root ret : Word) (slot : Fin 16)
    (idx : Fin 128) (i : Slot) (buf : Word) : Prop where
  saved : StatSaved r k root ret
  pc : Reached r l root 0x202c9b
  flow : Flow r (k+5) l (StackPart (stBase r k))
  ptr : reg (stage r l) 4 = stSp r k
  bp : reg (stage r l) 5 + (0xc8#8).signExtend 64 = stBuf r k
  proc : reg (stage r l) 7 = Roles.procAddr slot
  arg : reg (stage r l) 3 = buf
  upper : ∀ j, j=12 ∨ j=13 → reg (stage r l) j = reg (stage r k) j
  output : StatValue (r.state k).cpu.external (r.state l).cpu.external idx i slot (stBuf r k)

theorem sys_fstat_build (o : Ordinary r) (a : Entering r k root 0x202c00 ret 21)
    (tables : LiveTables (r.state k).cpu.external) (live : Resident (r.state k).cpu.external)
    (handle : fdOfile (r.state k).cpu.external slot fd = idx.val+1)
    (proc : reg (stage r k) 7 = Roles.procAddr slot) (arg : reg (stage r k) 6 = num fd.val)
    (dest : reg (stage r k) 2 = buf) (kind : StatSource (r.state k).cpu.external idx i) :
    ∃ t, StatFilled r k t root ret slot idx i buf := by
  obtain ⟨l,s⟩ := sys_fstat_clear o a tables handle proc arg dest
  obtain ⟨room,hi,loc,_⟩ := s.saved.space
  have lower := room.fst.lo
  have below := sub8Bound room.fst
  have span : ∀ x, StatArea (stBuf r k) x → StackPart (stBase r k) x := by
    rintro x ⟨h,g⟩
    constructor <;> omega
  have ob := ofileAddr_bounds idx
  have z4 := ofile4_toNat idx
  have z8 := ofile8_toNat idx
  have kk : ofileKind (r.state l).cpu.external idx = ofileKind (r.state k).cpu.external idx :=
    stackLoad s.full _ _ (by omega)
  rcases kind with ⟨good,which⟩|pipe
  · obtain ⟨t,pc,ptr,bp,bx,di,res,fl,regs⟩ := sys_fstat_inode o s.pc (live.flow s.full)
      (tables.flow s.full) s.file (by rw [kk]; exact good)
      ((stackLoad s.full _ _ (by omega)).trans which) s.bp s.ptr
      ((flowSpace s.flow room).limit (by decide)) s.buffer
    refine ⟨t,s.saved,pc,s.flow.trans (fl.allow ?_),ptr,?_,di.trans s.proc,bx.trans s.arg,
      fun j hj => (regs j hj).trans (s.upper j hj),?_⟩
    · rintro x (h|h)
      · exact ⟨h.1,by have := h.2; omega⟩
      · exact span x h
    · rw [bp,s.bp]
    · rw [StatValue,ite_eq_left good]
      exact sameStat res fun x hx => s.full.frame x (.inl (by omega)) (fun bad => by have := bad.1; omega)
  · obtain ⟨pc,di,regs,fl,res⟩ := sys_fstat_pipe o s.pc (tables.flow s.full) s.file
      (by rw [kk]; exact pipe) s.proc s.bp s.buffer s.cleared
    refine ⟨l+9,s.saved,pc,s.flow.trans (fl.allow span),
      (regs 4 (by decide) (by decide)).trans s.ptr,?_,di,
      (regs 3 (by decide) (by decide)).trans s.arg,?_,?_⟩
    · rw [regs 5 (by decide) (by decide),s.bp]
    · intro j hj
      have old := s.upper j hj
      rcases hj with rfl|rfl <;> exact (regs _ (by decide) (by decide)).trans old
    · have no : ¬(ofileKind (r.state k).cpu.external idx = 1 ∨ ofileKind (r.state k).cpu.external idx = 2) := by
        rcases pipe with eq|eq <;> rw [eq] <;> decide
      rw [StatValue,ite_eq_right no]
      have pb := Dispatch.procAddr_val slot
      have sl := slot.isLt
      have p700 := Pipes.small_add (a:=Roles.procAddr slot) (i:=700) (by omega)
      change (Roles.procAddr slot+700).toNat = _ at p700
      exact ⟨res.dev,res.ino,res.kind,res.uid.trans (stackLoad s.full _ _ (by omega)),res.size⟩

theorem StatFilled.full (s : StatFilled r k l root ret slot idx i buf) :
    Flow r k l (StackPart (reg (stage r k) 4)) :=
  s.saved.flow.trans (s.flow.allow fun _ h => ⟨h.1,Nat.lt_of_lt_of_le h.2 s.saved.bound⟩)

end Ramfs

section
variable {r : KernelRun} {root : Word} {k n : Nat}
namespace Direct
structure StackByte (x : Word) : Prop where
  lo : 0x1200000 ≤ x.toNat
  hi : x.toNat < 0x1600000

structure FileStackRange (m : Ram) (src : Nat → Word) (len : Nat) : Prop where
  place : ∀ i < len, StackByte (src i)
  present : ∀ i < len, (m[src i]?).isSome
  linear : ∀ i < len, virtualAt (src 0) + num i = virtualAt (src i)

structure FileStackBatch (m : Ram) (src dst : Nat → Word) (len : Nat) : Prop where
  source : FileStackRange m src len
  target : Range m dst len
  separate : ∀ i < len, ∀ j < len, src i ≠ dst j
  unique : ∀ i < len, ∀ j < len, dst i = dst j → i = j

end Direct

namespace Transfer
open Startup Startup.Window
variable {buf : Word} {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset StackPart FileStackBatch Moved)
variable {d : Bool} {sp ret hub : Word} {src dst : Nat → Word}

theorem fileStackProcedure (o : Ordinary r)
    (a : AtCall r k root (atOffset d 0x205970) ret sp (Roles.procAddr who)
      (if d then buf else hub) (if d then hub else buf) (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax)
    (batch : FileStackBatch (r.state k).cpu.external src dst n)
    (safe : ∀ i < n, sp.toNat ≤ (src i).toNat)
    (beginAt : Begins d (userAt (homeOf who) buf) hub src dst) :
    let l := k+copyCost buf n
    Pipes.Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧ Moved r k l src dst n (StackPart sp) := by
  have localBatch : Direct.StatusBatch (r.state k).cpu.external src dst n :=
    ⟨⟨fun j hj => ⟨(batch.source.place j hj).lo,(batch.source.place j hj).hi⟩,
      batch.source.present,batch.source.linear⟩,batch.target,batch.separate,batch.unique⟩
  obtain ⟨back,zero,moved⟩ := statusProcedure (d := d) (buf := buf) (hub := hub)
    o a low room map words sparse span pos cap localBatch beginAt
  exact ⟨back,zero,moved.flow,fun j hj =>
    moved.copied j hj (fun hit => Nat.not_lt_of_ge (safe j hj) hit.2)⟩

end Transfer
end

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l t : Nat} {root ret buf st sp : Word} {slot : Fin 16}
  {idx : Fin 128} {fd : Fin 32} {i : Slot} {live : Present}

def StatUser (slot : Fin 16) (buf : Word) := Direct.Seen (Transfer.userByte slot buf) 32

private theorem statBatch (ctx : Transfer.CopyContext r l root slot live buf 32)
    (mem : Clearable (r.state l).cpu.external st 32) (lo : 0x1200000 ≤ st.toNat) :
    Direct.FileStackBatch (r.state l).cpu.external (fun j => st+num j) (Transfer.userByte slot buf) 32 ∧
    Transfer.Begins true (Transfer.userAt (Transfer.homeOf slot) buf) st (fun j => st+num j)
      (Transfer.userByte slot buf) := by
  have hi := mem.hi
  have loc (j : Nat) (hj : j < 32) : (st+num j).toNat = st.toNat+j :=
    Pipes.small_add (by omega)
  refine ⟨⟨⟨?_,mem.live,?_⟩,Transfer.user_range slot ctx.span ctx.resident,?_,
    fun _ hj _ hq => Transfer.userByte_inj slot ctx.span hj hq⟩,?_,?_⟩
  · intro j hj
    have := loc j hj
    exact ⟨by omega,by omega⟩
  · intro j hj
    have := loc j hj
    rw [show st + num 0 = st from BitVec.add_zero _,Direct.virtualAt,ite_eq_left (by omega),
      Direct.virtualAt,ite_eq_left (by omega)]
  · intro j hj q hq eq
    have high := (Transfer.userByte_bounds slot ctx.span hq).1
    rw [← eq] at high
    have := loc j hj
    omega
  · simp only [↓reduceIte]
    rw [show st + num 0 = st from BitVec.add_zero _,Direct.virtualAt,ite_eq_left (by omega)]
  · simp [Transfer.userByte_zero]

theorem StatFilled.runCopy (s : StatFilled r k l root ret slot idx i buf) (o : Ordinary r)
    (bounded : (reg (stage r k) 4).toNat ≤ 0x1600000)
    (ctx : Transfer.CopyContext r k root slot live buf 32) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) 0
      (fun x => StackPart (reg (stage r k) 4) x ∨ StatUser slot buf x) ∧
    ∀ j < 32, (r.state t).cpu.external[Transfer.userByte slot buf j]? =
      (r.state l).cpu.external[stBuf r k+num j]? := by
  obtain ⟨room,hi,loc,mem⟩ := s.saved.space
  have a : Changed r l root 0x202c9f 2 (reg (stage r l) 5 + (0xc8#8).signExtend 64) :=
    lea64Step o s.pc 0x48 (by decide) 2 (.base 5 (.d8 0xc8)) (by decide) rfl rfl (by constructor; decide; decide; kernel_rfl)
  have b : Changed r (l+1) root 0x202ca4 1 32 :=
    mov32Imm32Step o a.dest 0xb9 (by unfold MovImmOpcode; decide) 32 (by constructor; decide; decide; kernel_rfl)
  have c : Changed r (l+2) root 0x202ca7 6 (reg (stage r (l+2)) 3) :=
    mov64RRStep o b.dest 0x48 0xde (by decide) rfl (by constructor; decide; decide; kernel_rfl)
  have before := (a.still.trans b.still).trans c.still
  have space := flowSpace (s.flow.trans (.plain before)) room
  have push : Pushed r (l+3) root 0x205b90 (stSp r k-8) 0x202cac :=
    call o c.dest (by rw [c.other 4 (by decide),b.other 4 (by decide),a.other 4 (by decide),s.ptr])
      space.fst 0x2ee4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have seen : AtCall r (l+4) root 0x205b90 0x202cac (stSp r k-8) (Roles.procAddr slot)
      buf (stBuf r k) (num 32) := by
    refine ⟨push.dest,push.ptr,push.keep push.entry,push.top,?_,?_,?_,?_⟩
    · rw [push.regs 7 (by decide),c.other 7 (by decide),b.other 7 (by decide),a.other 7 (by decide),s.proc]
    · rw [push.regs 6 (by decide),c.val,b.other 3 (by decide),a.other 3 (by decide),s.arg]
    · rw [push.regs 2 (by decide),c.other 2 (by decide),b.other 2 (by decide),a.val,s.bp]
    · rw [push.regs 1 (by decide),c.other 1 (by decide),b.val]; rfl
  have top := sub8Bound space.fst
  have low := space.fst.lo
  have pre : Flow r l (l+4) (StackPart (stSp r k)) := (Flow.plain before).trans (.push push top)
  have flow := s.flow.trans (pre.allow fun _ hx => ⟨hx.1,by have := hx.2; omega⟩)
  have all := s.saved.flow.trans (flow.allow fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 s.saved.bound⟩)
  have high := Transfer.stackHigh all bounded
  have cc : Transfer.CopyContext r (l+4) root slot live buf 32 :=
    ⟨ctx.map.keep high,ctx.words.move (Transfer.stackStatic all).frame,
      Transfer.keptTables high.ram ctx.sparse,ctx.span,ctx.resident.move ctx.span high.ram⟩
  obtain ⟨batch,start⟩ := statBatch cc (mem.flow flow) (by omega)
  have safe (j : Nat) (hj : j < 32) : (stSp r k-8).toNat ≤ (stBuf r k+num j).toNat := by
    have := mem.hi
    rw [num,Pipes.small_add (by omega)]; omega
  obtain ⟨back,zero,mv⟩ := Transfer.fileStackProcedure (d:=true) (n:=32) (hub:=stBuf r k) (buf:=buf) (who:=slot) o seen (by decide)
    (space.rest.move (fun _ x => push.keep x)) cc.map cc.words cc.sparse cc.span
    (by decide) (by decide) batch safe start
  have upper (j : BitVec 5) (hj : j=12 ∨ j=13) :
      reg (stage r (l+4+Transfer.copyCost buf 32)) j = reg (stage r k) j := by
    have eq := s.upper j hj
    rcases hj with rfl|rfl <;> rw [back.keep _ (by decide) (by decide),push.regs _ (by decide),
      c.other _ (by decide),b.other _ (by decide),a.other _ (by decide),eq]
  have away : ∀ x, StatUser slot buf x → 0x1600000 ≤ x.toNat := by
    rintro _ ⟨j,hj,rfl⟩
    have := (Transfer.userByte_bounds slot ctx.span hj).1; omega
  obtain ⟨final,ep⟩ := s.saved.finish o back.dest (back.ptr.trans (BitVec.sub_add_cancel _ _)) upper
    ((flow.allow fun _ hx => .inl hx).trans (mv.flow.allow (by
      rintro x (h|h)
      · exact .inl ⟨h.1,by have := h.2; omega⟩
      · exact .inr h))) away
  rw [zero] at final
  refine ⟨_,final,?_⟩
  intro j hj
  have m := mv.copied j hj
  have old : (r.state (l+4)).cpu.external[stBuf r k+num j]? =
      (r.state l).cpu.external[stBuf r k+num j]? := by
    have := mem.hi
    have locByte : (stBuf r k+num j).toNat = (stBuf r k).toNat+j := Pipes.small_add (by omega)
    exact pre.frame _ (.inl (by omega)) (fun h => by have := h.2; omega)
  exact ep.high.ram _ (.inr (Transfer.userByte_bounds slot ctx.span hj).1) |>.trans
      (m.trans old)
end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l : Nat} {root ret buf st : Word} {slot : Fin 16}
  {idx : Fin 128} {fd : Fin 32} {i : Slot} {live : Present}

private theorem statTransfer {m m₀ m₁ : Ram} (a : StatValue m m₀ idx i slot st)
    (copied : ∀ j < 32, m₁[Transfer.userByte slot buf j]? = m₀[st+num j]?) :
    StatValue m m₁ idx i slot (Transfer.userAt (Transfer.homeOf slot) buf) := by
  let dst := Transfer.userAt (Transfer.homeOf slot) buf
  have word (d n : Nat) (bound : d+n/8 ≤ 32) :
      memLoad m₁ (dst+num d) n = memLoad m₀ (st+num d) n := by
    apply memLoad_congr
    intro j hj
    have eq := copied (d+j) (by omega)
    change m₁[dst+num (d+j)]? = _ at eq
    change memByte m₁ (dst+num d+num j) = memByte m₀ (st+num d+num j)
    rw [BitVec.add_assoc,BitVec.add_assoc,num_add]
    exact congrArg (fun x : Option UInt8 => x.getD 0) eq
  have dev := word 0 64 (by decide)
  rw [show dst + num 0 = dst from BitVec.add_zero _,show st + num 0 = st from BitVec.add_zero _] at dev
  unfold StatValue at a ⊢
  split at a <;> rename_i h
  · rw [ite_eq_left h]
    exact ⟨dev.trans a.dev,(word 8 64 (by decide)).trans a.ino,(word 16 32 (by decide)).trans a.kind,
      (word 20 32 (by decide)).trans a.uid,(word 24 64 (by decide)).trans a.size⟩
  · rw [ite_eq_right h]
    exact ⟨dev.trans a.dev,(word 8 64 (by decide)).trans a.ino,(word 16 32 (by decide)).trans a.kind,
      (word 20 32 (by decide)).trans a.uid,(word 24 64 (by decide)).trans a.size⟩

theorem sys_fstat (o : Ordinary r) (a : Entering r k root 0x202c00 ret 21)
    (tables : LiveTables (r.state k).cpu.external) (liveMem : Resident (r.state k).cpu.external)
    (handle : fdOfile (r.state k).cpu.external slot fd = idx.val+1)
    (proc : reg (stage r k) 7 = Roles.procAddr slot) (arg : reg (stage r k) 6 = num fd.val)
    (dest : reg (stage r k) 2 = buf) (kind : StatSource (r.state k).cpu.external idx i)
    (ctx : Transfer.CopyContext r k root slot live buf 32) :
    ∃ t, SyscallResult r k t root ret (reg (stage r k) 4) 0
      (fun x => StackPart (reg (stage r k) 4) x ∨ StatUser slot buf x) ∧
      StatValue (r.state k).cpu.external (r.state t).cpu.external idx i slot
        (Transfer.userAt (Transfer.homeOf slot) buf) := by
  obtain ⟨l,s⟩ := sys_fstat_build o a tables liveMem handle proc arg dest kind
  obtain ⟨t,res,bytes⟩ := s.runCopy o (by have := a.stack.words.first.hi; omega) ctx
  exact ⟨t,res,statTransfer s.output bytes⟩

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k l t n len done : Nat} {root ret buf sp asked : Word} {slot : Fin 16}
  {idx : Fin 128} {fd : Fin 32} {i : Slot} {live : Present} {d : Harness.Pipe} {m m' : Ram}

theorem fs_position (f : Flow r k l
    (fun x => StackPart sp x ∨ RangeMask (positionAddr idx) 8 x)) (bd : sp.toNat ≤ 0x1600000) :
    SameFilesystem (r.state l).cpu.external (r.state k).cpu.external := by
  have := ofileAddr_bounds idx
  have := position_val idx
  refine ⟨fun x hx loc => f.frame x (.inl (by omega)) ?_,fun x hx => f.frame x (.inr hx) ?_⟩
  · unfold StackPart RangeMask; omega
  · unfold remoteByte at hx; unfold StackPart RangeMask; omega

theorem WriteEntry.initial (a : WriteEntry r k n l root ret slot idx i buf len) :
    SameFilesystem (r.state l).cpu.external (r.state k).cpu.external := by
  have hi := a.input.stack.cells.first.hi
  have s := fs_position a.call.flow (by omega)
  exact ⟨fun x hx loc => (s.low x hx loc).trans (a.input.lower x hx),s.high.trans a.input.high⟩

theorem SameFilesystem.exhausted (s : SameFilesystem m' m) (h : Exhausted m) :
    Exhausted m' := by
  have wc : wordCount m' = wordCount m := by
    rw [wordCount,s.load _ _ (by decide) (by decide)]; rfl
  intro b nz le
  rw [capacity,wc] at le
  have cap : wordCount m ≤ 262144 := Nat.min_le_right _ _
  have loc : (num (0x429300 + 8*((b-1)/64))).toNat = 0x429300 + 8*((b-1)/64) := by
    rw [num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [marked,s.load _ _ (by omega) (by omega)]
  exact h b nz le

theorem WriteEntry.run (a : WriteEntry r k n l root ret slot idx i buf len)
    (o : Ordinary r) (ctx : Transfer.CopyContext r k root slot live buf len)
    (res : Resident (r.state k).cpu.external) (pos : 0 < len)
    (spec : CanWrite (r.state k).cpu.external i (writePosition (r.state k).cpu.external idx i).toNat len) :
    ∃ t done, KernelWrite syscallBuffer r l t root 0x20283e i
      (writePosition (r.state k).cpu.external idx i).toNat len done := by
  let off := (writePosition (r.state k).cpu.external idx i).toNat
  have same := a.initial
  have space : Space (r.state l).cpu.external (reg (stage r l) 4) 17 := by
    rw [a.call.stack]
    exact (flowSpace a.call.flow a.input.room).rest
  have old : Resident (r.state l).cpu.external := by
    intro x lo hi
    rw [same.low _ (by omega) (.inr lo)]
    exact res x lo hi
  have map : Direct.Mapped r l root := ctx.map.keep ⟨same.high,a.call.flow.fixed.trans a.input.fixed⟩
  have scratch : Clearable (r.state l).cpu.external 0x629980 len := by
    have cap := a.cap
    refine ⟨by decide,by change 0x629980+len ≤ 0x1600000; omega,?_⟩
    intro j hj
    change ((r.state l).cpu.external[Pipes.scratch j]?).isSome
    rw [a.bytes j hj]; exact ctx.resident j hj
  have si : reg (stage r l) 6 = num off := by
    rw [a.offset]
    simp [num,off]
  have aligned : (pool (r.state l).cpu.external).toNat%4096 = 0 := by
    rw [pool,same.load _ _ (by decide) (by decide)]
    exact spec.aligned
  have running : generation (r.state l).cpu.external i ≠ 0 := by
    have := inodeAt_val i; have := i.isLt
    rw [generation,same.load _ _ (by omega) (by omega)]
    exact spec.live
  exact ramfs_write_kernel (io:=syscallBuffer) o a.call.entry space old a.tables map scratch
    a.call.ino si a.call.src a.call.count pos
    ⟨same.inv spec.inv,same.pages spec.pages,aligned,running,spec.index,spec.limit⟩

theorem sys_write_file (o : Ordinary r)
    (s : FileEntry r k root ret true 18 slot fd idx buf asked)
    (ok : flagsByte (r.state k).cpu.external idx &&& 3 ≠ 0)
    (which : ofileIdx (r.state k).cpu.external idx = BitVec.ofNat 32 i.val)
    (ctx : Transfer.CopyContext r k root slot live buf (amount asked))
    (area : Pipes.Area (r.state k).cpu.external d) (res : Resident (r.state k).cpu.external)
    (pos : 0 < amount asked)
    (spec : CanWrite (r.state k).cpu.external i (writePosition (r.state k).cpu.external idx i).toNat
      (amount asked)) :
    ∃ u done, FileWriteResult r k u root ret idx i (if done = 0 then noSpace else num done) ∧
      done ≤ amount asked ∧ (done < amount asked → Exhausted (r.state u).cpu.external) := by
  obtain ⟨n,l,a⟩ := sys_write_enter o s ok which ctx area res
  obtain ⟨t,done,w⟩ := a.run o ctx res pos spec
  obtain ⟨u,exit,flow⟩ := a.finish o w.result
  have final := fs_position (sp:=0x1200000) (idx:=idx)
    (flow.allow (fun _ hx => .inr hx)) (by decide)
  exact ⟨u,done,exit,w.le,fun lt => final.exhausted (w.exhausted lt)⟩

end Ramfs

namespace Ramfs
open Startup Startup.Window
variable {r : KernelRun} {k t n : Nat} {root ret buf sp value : Word} {slot : Fin 16}
  {idx : Fin 128} {i : Slot} {live : Present} {io : KernelBuffer} {target : Option Word}

end Ramfs

end JobChannel.HTTPS.Agent.Low
