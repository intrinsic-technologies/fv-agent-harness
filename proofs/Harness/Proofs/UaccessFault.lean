import Harness.Proofs.ProbeDenied
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.PageTable Kernel.Spec.Elf
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
open Pipes
variable {r : KernelRun} {k l n i : Nat} {root buf sp ret va e : Word}
variable {who : Fin 16} {mem mem' : Ram} {live : Present}
open HybridBytes
open _root_.JobChannel.Harness (chunkMax)
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart)
variable {write : Bool}

theorem sizingStart (o : Ordinary r) (h : Reached r k root 0x207d00)
    (ptr : reg (stage r k) 4 = sp) (room : Space (r.state k).cpu.external sp 1)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 who.val)
    (si : reg (stage r k) 6 = buf) (dx : reg (stage r k) 2 = buf + num n)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (nw : buf.toNat+n < 2^64) (miss : buf.toNat < 2^32 ∨ 0x104000000 < buf.toNat+n)
    (size : SizeWord who (r.state k).cpu.external) :
    let l := k + (if buf.toNat < 2^32 then 20 else 23)
    Pushed r k root 0x207d01 (sp-8) (reg (stage r k) 5) ∧
    LeafSteps r (k+1) l ∧ Reached r l root 0x207df1 ∧
    reg (stage r l) 7 = num who.val ∧
    reg (stage r l) 6 = buf ∧ reg (stage r l) 2 = num (buf.toNat+n) ∧
    (reg (stage r l) 1).setWidth 32 = (if write then 1 else 0) ∧
    reg (stage r l) 0 = 0xfffffffffffffff2 ∧
    reg (stage r l) 9 = num (hugeBytes who) + 0x200000000 ∧
    cc (stage r l) 2 = decide (buf.toNat < hugeVaBase) := by
  have store : Pushed r k root 0x207d01 (sp-8) (reg (stage r k) 5) :=
    push o h (by rw [ptr]) room.fst 0x55 (by unfold PushOpcode; decide) b207d00
  rw [BitVec.add_comm,endWord] at dx
  obtain ⟨a,h1,di1,si1,dx1,cx1,z⟩ := checkStart o store.dest (who := who) (write := write)
    (by rw [store.regs 7 (by decide),di]) ((store.regs 6 (by decide)).trans si)
    ((store.regs 2 (by decide)).trans dx) (by rw [store.regs 1 (by decide),cx])
  dsimp only
  by_cases lo : buf.toNat < 2^32
  · rw [ite_eq_left lo]
    have j := cond32 o h1 4 0x96 true (z.trans (decide_eq_true lo)) b207d0d (by decide)
    have before := a.trans (retainedLeaf j)
    obtain ⟨s,done⟩ := hugeBounds (write := write) o j.dest ((j.regs 7).trans di1)
      ((j.regs 6).trans si1) ((j.regs 2).trans dx1) (by rw [j.regs 1,cx1])
      (size.keep (fun x hx => (store.over.trans (Over.plain before.still)).frame x (by omega)))
    exact ⟨store,before.trans s,done⟩
  rw [ite_eq_right lo]
  obtain ⟨b,h2,di2,si2,dx2,cx2,gt⟩ := checkCeiling o h1 di1 si1 dx1 cx1
    (z.trans (decide_eq_false lo)) nw
  have j := cond32 o h2 7 0x83 true (gt.trans (decide_eq_true (miss.resolve_left lo))) b207d20 (by decide)
  have before := (a.trans b).trans (retainedLeaf j)
  obtain ⟨s,done⟩ := hugeBounds (write := write) o j.dest ((j.regs 7).trans di2)
    ((j.regs 6).trans si2) ((j.regs 2).trans dx2) (by rw [j.regs 1,cx2])
    (size.keep (fun x hx => (store.over.trans (Over.plain before.still)).frame x (by omega)))
  exact ⟨store,before.trans s,done⟩

theorem check_leaves_fault (o : Ordinary r) (h : Reached r k root 0x207d00)
    (ptr : reg (stage r k) 4 = sp) (top : Contains (r.state k).cpu.external sp ret)
    (room : Space (r.state k).cpu.external sp 1) (low : ret.toNat < 2^32)
    (di : (reg (stage r k) 7).setWidth 32 = BitVec.ofNat 32 who.val)
    (si : reg (stage r k) 6 = buf) (dx : reg (stage r k) 2 = buf + num n)
    (cx : (reg (stage r k) 1).setWidth 32 = if write then 1 else 0)
    (pos : 0 < n) (cap : n ≤ chunkMax) (nw : buf.toNat + n < 2^64)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf n write) :
    let l := k + checkFaultCost (r.state k).cpu.external who buf n write
    Back r k l root ret sp ∧ reg (stage r l) 0 = 0xfffffffffffffff2 ∧
      Flow r k l (StackPart sp) := by
  dsimp only
  unfold checkFaultCost
  cases bad with
  | wrap ovf => omega
  | below lo hi size =>
    have entered := sizingStart o h ptr room di si dx cx nw (.inl lo) size
    dsimp only at entered
    rw [ite_eq_left lo] at entered ⊢
    obtain ⟨store,s,pc,_,_,_,_,ax,_,z⟩ := entered
    have lt : buf.toNat < hugeVaBase := by unfold hugeVaBase; omega
    have j := cond32 o pc 2 0x8d true (z.trans (decide_eq_true lt)) b207df1 (by decide)
    exact leafBack o top low store (s.trans (retainedLeaf j)) j.dest ((j.regs 0).trans ax) b207e84 b207e85
  | above hi _ size outside =>
    have ge : ¬buf.toNat < 2^32 := by unfold chunkMax at cap; omega
    have entered := sizingStart o h ptr room di si dx cx nw (.inr hi) size
    dsimp only at entered
    rw [ite_eq_right ge] at entered ⊢
    rw [ite_eq_right (Nat.not_le.mpr hi)]
    obtain ⟨store,s,pc,di1,si1,dx1,cx1,ax,limit,z⟩ := entered
    by_cases lt : buf.toNat < hugeVaBase
    · rw [ite_eq_left lt]
      have j := cond32 o pc 2 0x8d true (z.trans (decide_eq_true lt)) b207df1 (by decide)
      exact leafBack o top low store (s.trans (retainedLeaf j)) j.dest ((j.regs 0).trans ax) b207e84 b207e85
    have over := outside.resolve_left lt
    rw [ite_eq_right lt,ite_eq_left over]
    obtain ⟨t,pc2,_,_,_,_,ax2,z2⟩ := hugeCeiling o pc di1 si1 dx1 cx1 ax limit
      (z.trans (decide_eq_false lt)) nw
    have j := cond32 o pc2 2 0x84 true (z2.trans (decide_eq_true over)) b207dfa (by decide)
    exact leafBack o top low store ((s.trans t).trans (retainedLeaf j)) j.dest
      ((j.regs 0).trans ax2) b207e84 b207e85
  | badPage lo hi row rd1 fail =>
    rw [ite_eq_right (Nat.not_lt.mpr lo),ite_eq_left hi]
    obtain ⟨store,s,pc,pt,cursor,last,mask,base,_⟩ := probeStart o h ptr room di si dx cx row lo hi pos
    have high := (s.still.high.trans store.high).ram
    have p1 : page buf.toNat < pages := by unfold page pages startVA; omega
    obtain ⟨t,z⟩ := baseTest o pc (pos := buf.toNat) cursor base mask pt lo (by omega)
      (pteBacked_move who p1 high rd1)
    have flag := z.trans (pteHasPerm_move who p1 high)
    have first := s.trans (t.leaf (by decide +kernel))
    rcases fail with denied | ⟨ok,cross,rd2,denied⟩
    · rw [denied,ite_eq_right (by decide)]
      obtain ⟨fin,d,ax⟩ := baseFail o t.dest (flag.trans denied)
      exact leafBack o top low store (first.trans fin) d ax b207e8d b207e8e
    rw [ok,ite_eq_left rfl]
    obtain ⟨b,step⟩ := baseNext o t.dest (pos := buf.toNat) (flag.trans ok)
      ((t.kept 6 (by decide)).trans cursor) ((t.kept 2 (by decide)).trans last) (by omega) nw
    rw [ite_eq_left cross] at b
    have second := first.trans (b.leaf (by decide +kernel))
    have high2 := (second.still.high.trans store.high).ram
    have p2 : page (following buf.toNat) < pages := by unfold page pages startVA; omega
    obtain ⟨t2,z2⟩ := baseTest (who := who) (write := write) o b.dest (pos := following buf.toNat)
      (step.trans (congrArg num (by unfold following; omega)))
      (by rw [b.kept 8 (by decide),t.kept 8 (by decide),base])
      (by rw [b.kept 1 (by decide),t.kept 1 (by decide),mask])
      (by rw [b.kept 7 (by decide),t.kept 7 (by decide),pt])
      (by unfold following; omega) (by omega) (pteBacked_move who p2 high2 rd2)
    obtain ⟨fin,d,ax⟩ := baseFail o t2.dest ((z2.trans (pteHasPerm_move who p2 high2)).trans denied)
    exact leafBack o top low store ((second.trans (t2.leaf (by decide +kernel))).trans fin)
      d ax b207e8d b207e8e
  | badHuge lo hi row size rd1 fail =>
    have ge : ¬buf.toNat < 2^32 := by unfold hugeVaBase at lo; omega
    have above : 0x104000000 < buf.toNat+n := by unfold hugeVaBase at lo; omega
    have entered := sizingStart o h ptr room di si dx cx nw (.inr above) size
    dsimp only at entered
    rw [ite_eq_right ge] at entered ⊢
    rw [ite_eq_right (Nat.not_le.mpr above),ite_eq_right (Nat.not_lt.mpr lo),
      ite_eq_right (Nat.not_lt.mpr hi)]
    obtain ⟨store,s,pc,di1,si1,dx1,cx1,ax,limit,z⟩ := entered
    obtain ⟨a,pc2,di2,si2,dx2,cx2,ax2,z2⟩ := hugeCeiling o pc di1 si1 dx1 cx1 ax limit
      (z.trans (decide_eq_false (Nat.not_lt.mpr lo))) nw
    have j := cond32 o pc2 2 0x84 false (z2.trans (decide_eq_false (Nat.not_lt.mpr hi))) b207dfa (by decide)
    have before := (s.trans a).trans (retainedLeaf j)
    obtain ⟨b,pc3,di3,si3,dx3,cx3,ax3⟩ := hugeTable o j.dest (write := write)
      ((j.regs 7).trans di2) ((j.regs 6).trans si2) ((j.regs 2).trans dx2)
      (by rw [j.regs 1,cx2]) ((j.regs 0).trans ax2)
      (row.move (store.over.trans (Over.plain before.still)).frame)
    obtain ⟨c,pc4,pt,cursor,last,mask,base,ans⟩ := hugeSetup o pc3 di3 si3 dx3 cx3 ax3 (by omega) nw
    have start := (before.trans b).trans c
    have hh : hugeVa who buf.toNat := ⟨lo,by omega⟩
    have mv := hugeWordMove (write := write) hh (start.still.high.trans store.high).ram
    obtain ⟨t,perm⟩ := hugeTest o pc4 cursor base mask pt hh (mv.1 rd1)
    have flag := perm.trans mv.2
    have first := start.trans (t.leaf (by decide +kernel))
    have answer := (t.kept 0 (by decide)).trans ans
    rcases fail with denied | ⟨ok,cross,rd2,denied⟩
    · rw [denied,ite_eq_right (by decide)]
      obtain ⟨fin,d,v⟩ := hugeFail o t.dest (flag.trans denied) answer
      exact leafBack o top low store (first.trans fin) d v b207e84 b207e85
    rw [ok,ite_eq_left rfl]
    obtain ⟨u,step⟩ := hugeNext o t.dest (pos := buf.toNat) (flag.trans ok)
      ((t.kept 6 (by decide)).trans cursor) ((t.kept 2 (by decide)).trans last) cross nw
    have second := first.trans (u.leaf (by decide +kernel))
    have hh2 := hugeFollow hh (by omega)
    have mv2 := hugeWordMove (write := write) hh2 (second.still.high.trans store.high).ram
    obtain ⟨t2,perm2⟩ := hugeTest (write := write) o u.dest (pos := hugeFollowing buf.toNat)
      (step.trans (congrArg num (by unfold hugeFollowing hugePageSize; omega)))
      (by rw [u.kept 8 (by decide),t.kept 8 (by decide),base])
      (by rw [u.kept 1 (by decide),t.kept 1 (by decide),mask])
      (by rw [u.kept 7 (by decide),t.kept 7 (by decide),pt]) hh2 (mv2.1 rd2)
    obtain ⟨fin,d,v⟩ := hugeFail o t2.dest ((perm2.trans mv2.2).trans denied)
      ((t2.kept 0 (by decide)).trans ((u.kept 0 (by decide)).trans answer))
    exact leafBack o top low store ((second.trans (t2.leaf (by decide +kernel))).trans fin)
      d v b207e84 b207e85

theorem uaccessOkFault (o : Ordinary r)
    (a : AtCall r k root 0x205890 ret sp (Roles.procAddr who) buf (num n) (if write then 1 else 0))
    (low : ret.toNat < 2 ^ 32) (space : Cell (r.state k).cpu.external (sp - 8))
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf n write) :
    let l := k + uaccessFaultCost (r.state k).cpu.external who buf n write
    Pipes.Back r k l root ret sp ∧
    reg (stage r l) 0 = 0xfffffffffffffff2 ∧
    Flow r k l (StackPart sp) := by
  dsimp only
  unfold uaccessFaultCost
  by_cases ovf : 2^64 ≤ buf.toNat+n
  · rw [ite_eq_left ovf]
    exact uaccessOkFaultWrap o a low space pos cap ovf
  rw [ite_eq_right ovf,←Nat.add_assoc]
  have nw := Nat.lt_of_not_ge ovf
  refine probeDispatch (write := write) (cost := checkFaultCost (r.state k).cpu.external who buf n write)
    (answer := 0xfffffffffffffff2) o a space pos cap nw ?_
  intro fl pc ptr top room di si dx cx
  have high := (stackHigh fl (by have := a.cell.hi; omega)).ram
  dsimp only
  rw [← checkFaultCost_eq (write := write) (who := who) (buf := buf) pos high]
  exact check_leaves_fault (write := write) o pc ptr top room low di si dx cx pos cap nw
    (bad.keep pos (stackStatic fl).frame high)

theorem uaccessOkProbeReturn (o : Ordinary r)
    (a : AtCall r k root 0x205890 0x2025eb sp (Roles.procAddr who) buf (num n) 1)
    (space : Cell (r.state k).cpu.external (sp - 8))
    (pos : 0 < n) (cap : n ≤ chunkMax)
    (bad : InvalidUserSpan (r.state k).cpu.external who buf n true) :
    let l := k + uaccessFaultCost (r.state k).cpu.external who buf n true
    ProbeReturn r k l root sp ∧
    reg (stage r l) 0 = 0xfffffffffffffff2 ∧
    Flow r k l (StackPart sp) := by
  obtain ⟨bk, ans, fl⟩ := uaccessOkFault (write := true) o a (by decide) space pos cap bad
  have spHi : sp.toNat ≤ 0x1600000 := by have := a.cell.hi; omega
  exact ⟨⟨bk, stackStatic fl, stackHigh fl spHi, fun _ c => fl.cell c⟩, ans, fl⟩

end Transfer
end JobChannel.HTTPS.Agent.Low
