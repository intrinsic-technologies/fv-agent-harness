import Harness.Proofs.HybridCopySpan

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Range Moved Place virtualAt stackBelow)
variable {r : KernelRun} {k l n i j : Nat} {root buf sp ret va pa hub : Word}
variable {who : Fin 16} {mem mem' : Ram} {d : Bool}
open Startup.Window (page)
open Pipes (Back Over)
open HybridBytes
variable {pos stop : Nat}

private theorem test32 {big : Bool} {x : Word}
    (p : ramReadU64 mem x &&& Hybrid.need big d = Hybrid.need big d) :
    memLoad mem x 32 &&& (if big then hugeMask d else needMask d) =
      (if big then hugeMask d else needMask d) := by
  rw [ramReadU64_eq_memLoad] at p
  have eq : (Hybrid.need big d).setWidth 32 = if big then hugeMask d else needMask d := by
    cases big <;> cases d <;> rfl
  rw [low32,←eq,←BitVec.setWidth_and,p]

private theorem basePerm (a : Span mem who buf n d pa)
    (fromBuf : buf.toNat ≤ pos) (lt : pos < buf.toNat+n) (hb : Hybrid.baseWindow pos) :
    Backed mem (pte (homeOf who) (page pos)) 4 ∧
    pteHasPerm mem who (page pos) d = true := by
  have x := Hybrid.uaccess_ok_iff.mp a.allow (pos-buf.toNat) (by omega)
  have rd := a.table (pos-buf.toNat) (by omega)
  rw [Nat.add_sub_of_le fromBuf] at x rd
  have eq : Hybrid.entryAddr who pos = pte (homeOf who) (page pos) := by
    rw [Hybrid.entryAddr,ite_eq_left hb,←ptAddress,Nat.mul_comm 8]
    rfl
  rw [pteHasPerm,←eq,beq_iff_eq]
  exact ⟨firstFour rd,test32 (big := false) ((Hybrid.need_iff ..).mpr
    ⟨x.2.1.1,by simp,x.2.2⟩)⟩

private theorem hugePerm (a : Span mem who buf n d pa)
    (fromBuf : buf.toNat ≤ pos) (lt : pos < buf.toNat+n) (hh : hugeVa who pos) :
    Backed mem (Hybrid.entryAddr who pos) 4 ∧ hugeHasPerm mem who pos d = true := by
  have x := Hybrid.uaccess_ok_iff.mp a.allow (pos-buf.toNat) (by omega)
  have rd := a.table (pos-buf.toNat) (by omega)
  rw [Nat.add_sub_of_le fromBuf] at x rd
  rw [hugeHasPerm,beq_iff_eq]
  exact ⟨firstFour rd,test32 (big := true) ((Hybrid.need_iff ..).mpr
    ⟨x.2.1.1,fun _ => x.2.1.2 (Hybrid.huge_not_base hh),x.2.2⟩)⟩

private theorem hugeLast (o : Ordinary r) (h : Reached r k root 0x207e72)
    (ok : cc (stage r k) 4 = true)
    (si : reg (stage r k) 6 = num (pos/hugePageSize*hugePageSize))
    (dx : reg (stage r k) 2 = num stop)
    (last : ¬ hugeFollowing pos < stop) (hh : hugeVa who pos) (bd : stop < 2^64) :
    LeafSteps r k (k+5) ∧ Reached r (k+5) root 0x207e82 ∧ reg (stage r (k+5)) 0 = 0 := by
  have jump := cond8 o h 5 0x10 false (by rw [ccNotZero,ok]; rfl) b207e72 (by decide)
  have a := op207e74 o jump.dest
  obtain ⟨t,f⟩ := op207e7b o a.dest
  have step : reg (stage r (k+2)) 6 = num (hugeFollowing pos) := by
    rw [a.val,jump.regs 6,si]
    exact num_add _ hugePageSize
  have flag : cc (stage r (k+3)) 2 = false := by
    have := Hybrid.huge_limits hh
    rw [ccBelow f,step,a.other 2 (by decide),jump.regs 2,dx,
      wordNat (by unfold hugeFollowing hugePageSize; omega),wordNat bd,decide_eq_false last]
  have b := cond8 o t.dest 2 0xe0 false flag b207e7e (by decide)
  have clear := op207e80 o b.dest
  exact ⟨((((retainedLeaf jump).trans (changedLeaf a (by decide))).trans (retainedLeaf t)).trans
    (retainedLeaf b)).trans (changedLeaf clear (by decide)),clear.dest,clear.val⟩

def probeCost (buf : Word) (n : Nat) : Nat :=
  if Hybrid.baseWindow buf.toNat then 31 + 9 * visits buf n
  else if hugeFollowing buf.toNat < buf.toNat+n then 64 else 55

theorem check_leaves (o : Ordinary r) (h : Reached r k root 0x207d00)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp 1) (low : ret.toNat < 2^32)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 who.val)
    (si : reg (stage r k) 6 = buf) (dx : reg (stage r k) 2 = buf + num n)
    (cx : (reg (stage r k) 1).setWidth 32 = if d then 1 else 0)
    (words : BulkRow who (r.state k).cpu.external)
    (a : Span (r.state k).cpu.external who buf n d pa)
    (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k + probeCost buf n
    Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧ Flow r k l (StackPart sp) := by
  have nw := a.noWrap
  change n ≤ 4096 at cap
  dsimp only [probeCost]
  rcases (a.allow.resolve_left (Nat.ne_of_gt pos)).2 with ⟨lo,hi,_⟩|⟨lo,hi,_⟩
  · have hb : Hybrid.baseWindow buf.toNat := ⟨lo,by omega⟩
    rw [ite_eq_left hb]
    change 0x100000000 ≤ buf.toNat at lo
    change buf.toNat+n ≤ 0x104000000 at hi
    obtain ⟨store,s,pc,pt,cursor,last,mask,base,zero⟩ := probeStart o h ptr room di si dx cx
      words.toRow lo hi pos
    obtain ⟨rd,ok⟩ := basePerm (a.keep (s.still.high.trans store.high).ram) (Nat.le_refl _) (by omega) hb
    obtain ⟨t,z⟩ := baseTest o pc (pos := buf.toNat) cursor base mask pt lo (by omega) rd
    obtain ⟨b,step⟩ := baseNext o t.dest (pos := buf.toNat) (z.trans ok)
      ((t.kept 6 (by decide)).trans cursor) ((t.kept 2 (by decide)).trans last) (by omega) nw
    have first := (s.trans (t.leaf (by decide +kernel))).trans (b.leaf (by decide +kernel))
    have ans := (b.kept 0 (by decide)).trans ((t.kept 0 (by decide)).trans zero)
    by_cases cross : following buf.toNat < buf.toNat+n
    · rw [ite_eq_left cross] at b
      rw [show visits buf n = 2 by unfold visits; rw [ite_eq_left (by unfold following at cross; omega)]]
      have ge : buf.toNat ≤ following buf.toNat := by unfold following; omega
      have hb2 : Hybrid.baseWindow (following buf.toNat) := ⟨by change 0x100000000 ≤ _; omega,
        by change _ < 0x104000000; omega⟩
      obtain ⟨rd2,ok2⟩ := basePerm (a.keep (first.still.high.trans store.high).ram) ge cross hb2
      obtain ⟨t2,z2⟩ := baseTest (who := who) (write := d) o b.dest (pos := following buf.toNat)
        (step.trans (congrArg num (by unfold following; omega)))
        (by rw [b.kept 8 (by decide),t.kept 8 (by decide),base])
        (by rw [b.kept 1 (by decide),t.kept 1 (by decide),mask])
        (by rw [b.kept 7 (by decide),t.kept 7 (by decide),pt]) (by omega) (by omega) rd2
      obtain ⟨b2,_⟩ := baseNext o t2.dest (pos := following buf.toNat) (z2.trans ok2)
        (by rw [t2.kept 6 (by decide),step]; apply congrArg num; unfold following; omega)
        (by rw [t2.kept 2 (by decide),b.kept 2 (by decide),t.kept 2 (by decide),last]) (by omega) nw
      rw [ite_eq_right (by unfold following; omega)] at b2
      have jump := jump32 o b2.dest 0xdb b207da4 (by decide)
      have second := (first.trans (t2.leaf (by decide +kernel))).trans (b2.leaf (by decide +kernel))
      exact leafBack o top low store (second.trans (retainedLeaf jump)) jump.dest
        ((jump.regs 0).trans ((b2.kept 0 (by decide)).trans ((t2.kept 0 (by decide)).trans ans)))
        b207e84 b207e85
    rw [ite_eq_right cross] at b
    rw [show visits buf n = 1 by unfold visits; rw [ite_eq_right (by unfold following at cross; omega)]]
    have jump := jump32 o b.dest 0xdb b207da4 (by decide)
    exact leafBack o top low store (first.trans (retainedLeaf jump)) jump.dest
      ((jump.regs 0).trans ans) b207e84 b207e85
  · have hh : hugeVa who buf.toNat := ⟨lo,by omega⟩
    have ge : ¬buf.toNat < 2^32 := by unfold hugeVaBase at lo; omega
    have above : 0x104000000 < buf.toNat+n := by unfold hugeVaBase at lo; omega
    have entered := sizingStart o h ptr room di si dx cx nw (.inr above) words.sizeWord
    dsimp only at entered
    rw [ite_eq_right ge] at entered
    rw [ite_eq_right (Hybrid.huge_not_base hh)]
    obtain ⟨store,s,pc,di1,si1,dx1,cx1,ax,limit,z⟩ := entered
    obtain ⟨b,pc2,di2,si2,dx2,cx2,ax2,z2⟩ := hugeCeiling o pc di1 si1 dx1 cx1 ax limit
      (z.trans (decide_eq_false (Nat.not_lt.mpr lo))) nw
    have jump := cond32 o pc2 2 0x84 false (z2.trans (decide_eq_false (Nat.not_lt.mpr hi))) b207dfa (by decide)
    have before := (s.trans b).trans (retainedLeaf jump)
    obtain ⟨body,pc3,di3,si3,dx3,cx3,ax3⟩ := hugeTable o jump.dest (write := d)
      ((jump.regs 7).trans di2) ((jump.regs 6).trans si2) ((jump.regs 2).trans dx2)
      (by rw [jump.regs 1,cx2]) ((jump.regs 0).trans ax2)
      (words.toRow.move (store.over.trans (Over.plain before.still)).frame)
    obtain ⟨c,pc4,pt,cursor,last,mask,base,_⟩ := hugeSetup o pc3 di3 si3 dx3 cx3 ax3 (by omega) nw
    have start := (before.trans body).trans c
    obtain ⟨rd,ok⟩ := hugePerm (a.keep (start.still.high.trans store.high).ram) (Nat.le_refl _) (by omega) hh
    obtain ⟨t,perm⟩ := hugeTest o pc4 cursor base mask pt hh rd
    have first := start.trans (t.leaf (by decide +kernel))
    by_cases cross : hugeFollowing buf.toNat < buf.toNat+n
    · rw [ite_eq_left cross]
      obtain ⟨u,step⟩ := hugeNext o t.dest (pos := buf.toNat) (perm.trans ok)
        ((t.kept 6 (by decide)).trans cursor) ((t.kept 2 (by decide)).trans last) cross nw
      have second := first.trans (u.leaf (by decide +kernel))
      have hh2 := hugeFollow hh (by omega)
      obtain ⟨rd2,ok2⟩ := hugePerm (a.keep (second.still.high.trans store.high).ram)
        (by unfold hugeFollowing hugePageSize; omega) cross hh2
      obtain ⟨t2,perm2⟩ := hugeTest (write := d) o u.dest (pos := hugeFollowing buf.toNat)
        (step.trans (congrArg num (by unfold hugeFollowing hugePageSize; omega)))
        (by rw [u.kept 8 (by decide),t.kept 8 (by decide),base])
        (by rw [u.kept 1 (by decide),t.kept 1 (by decide),mask])
        (by rw [u.kept 7 (by decide),t.kept 7 (by decide),pt]) hh2 rd2
      obtain ⟨fin,dest,val⟩ := hugeLast o t2.dest (perm2.trans ok2)
        (by rw [t2.kept 6 (by decide),step]; apply congrArg num; unfold hugeFollowing hugePageSize; omega)
        (by rw [t2.kept 2 (by decide),u.kept 2 (by decide),t.kept 2 (by decide),last])
        (by unfold hugeFollowing hugePageSize; omega) hh2 nw
      exact leafBack o top low store ((second.trans (t2.leaf (by decide +kernel))).trans fin)
        dest val b207e82 b207e83
    rw [ite_eq_right cross]
    obtain ⟨fin,dest,val⟩ := hugeLast o t.dest (perm.trans ok)
      ((t.kept 6 (by decide)).trans cursor) ((t.kept 2 (by decide)).trans last) cross hh nw
    exact leafBack o top low store (first.trans fin) dest val b207e82 b207e83

def checkCost (buf : Word) (n : Nat) := 13 + probeCost buf n

theorem uaccess_ok (o : Ordinary r)
    (a : AtCall r k root 0x205890 ret sp (Roles.procAddr who) buf (num n) (if d then 1 else 0))
    (low : ret.toNat < 2^32) (space : Cell (r.state k).cpu.external (sp-8))
    (words : BulkRow who (r.state k).cpu.external)
    (span : Span (r.state k).cpu.external who buf n d pa) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k + checkCost buf n
    Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧ Flow r k l (StackPart sp) := by
  dsimp only [checkCost]
  rw [←Nat.add_assoc]
  refine probeDispatch (write := d) (cost := probeCost buf n) (answer := 0)
    o a space pos cap span.noWrap ?_
  intro fl pc ptr top room di si dx cx
  exact check_leaves o pc ptr top room low di si dx cx (words.move (stackStatic fl).frame)
    (span.keep (stackHigh fl (by have := a.cell.hi; omega)).ram) pos cap

end JobChannel.HTTPS.Agent.Low.Transfer.HybridCopy
