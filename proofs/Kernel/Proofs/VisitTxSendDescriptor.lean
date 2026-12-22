import Kernel.Proofs.VisitTxSendTail
import Kernel.Proofs.NetRunTxJournal

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Layout
open Direct.SlotModel.NetRun.Send
open Direct.SlotModel.NetRun.Send.Checked (Exact)
open StackOnly.RxRoute (Stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {op : Form} {pc : Addr} {x y : View} {Q R : View → Prop} {n k p : Nat}

inductive Program (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x : View} {Q : View → Prop} : Q x → Program w D J 0 x Q
  | step {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} : HighCert.Origin D J x pc op →
      Direct.HighCert.PublicAt w D x op → x.pc = pc → op.guard x → Stamp False pc op →
      (∀ s q v, (q,v) ∈ (op.eval x s).write.journal → ¬ Untouched q) →
      (∀ s, Program w D J n ((op.eval x s).apply x) Q) → Program w D J (n+1) x Q

theorem Program.dma (other : Stamp False pc op) (site : FlowCert.DmaSite pc op)
    (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample, Exact J (op.eval x sample).write)
    (next : ∀ sample, Program w D J n ((op.eval x sample).apply x) Q) :
    Program w D J (n+1) x Q :=
  let origin : HighCert.Origin D J x pc op :=
    .dma site fun s q v hit _ => (log s q v hit).1
  .step origin ((Direct.HighCert.Public.direct site.stable).atView origin.stable)
    ip g other (fun s q v hit => (log s q v hit).2) next

theorem Program.ofDirect (h : Code n x Q) : Program w D J n x Q := by
  induction h with
  | done out => exact .done out
  | @issue _ y _ _ _ site ip g safe _ ih =>
    let origin := HighCert.Origin.direct (D := D) (J := J) (x := y) site.site
    exact .step origin ((Direct.HighCert.Public.direct site.site.stable).atView origin.stable)
      ip g site.other (fun s => (safe s).2) ih

theorem Program.bind (h : Program w D J n x Q) (next : ∀ y, Q y → Program w D J k y R) :
    Program w D J (n+k) x R := by
  induction h with
  | done out => rw [Nat.zero_add]; exact next _ out
  | step site pub ip g other safe _ ih =>
    rw [Nat.succ_add]
    exact .step site pub ip g other safe fun s => ih s next

theorem Program.weaken (h : Program w D J n x Q) (f : ∀ y, Q y → R y) :
    Program w D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

abbrev Route (w : InitialWorld) (p : Nat) := Program w DmaRun.InputByte (Log p)

theorem storeWord {pc next : Addr} {d v : BitVec 32} {n : Nat} {Q : View → Prop}
    (off : Nat) (site : FlowCert.DmaSite pc (Direct.NetRun.dmaImm32 (.base 0 (.d32 d)) v))
    (stamp : Stamp False pc (Direct.NetRun.dmaImm32 (.base 0 (.d32 d)) v))
    (ptr : 0x1604000#64 + y.regs[0] = Tx.descriptorAtRank p)
    (disp : d.signExtend 64 = 0x1604000#64 + bump off) (fit : off + 4 ≤ 16)
    (succ : pc + 10 = next) (ip : y.pc = pc)
    (cont : Route w p n ⟨next,y.regs,y.flags,
      memStore y.ram (Tx.descriptorAtRank p + bump off) v⟩ Q) :
    Route w p (n+1) y Q := by
  have addr : y.regs[0] + d.signExtend 64 = Tx.descriptorAtRank p + bump off := by
    rw [disp,← BitVec.add_assoc,BitVec.add_comm y.regs[0],ptr]
  have g := (inside p).sub off 4 fit
  refine Program.dma stamp site ip ?_ ?_ fun _ => ?_
  · change Inside Direct.FlowCert.Dma (y.regs[0]+d.signExtend 64) 4
    rw [addr]
    exact g.mono fun _ h => inputDma h.input
  · intro sample
    change Exact (Log p) (.store (y.regs[0]+d.signExtend 64) (v.signExtend 32))
    rw [addr]
    exact NetRun.Send.Checked.logged g _
  · change Route w p n ⟨y.pc+10,y.regs,y.flags,
      memStore y.ram (y.regs[0]+d.signExtend 64) (v.signExtend 32)⟩ Q
    rw [ip,succ,addr,show v.signExtend 32 = v by bv_kernel]
    exact cont

theorem writeMeta (ip : y.pc = 0x209547)
    (ptr : 0x1604000#64 + y.regs[0] = Tx.descriptorAtRank p) :
    Route w p 3 y (fun z => z.pc = 0x209565 ∧ z.regs = y.regs ∧
      z.ram = initialized y.ram p) := by
  refine storeWord (next := 0x209551) 4 NetRun.ip209547 ⟨by decide,by decide,rfl⟩ ptr (by decide +kernel) (by decide) rfl ip ?_
  refine storeWord (next := 0x20955b) 8 NetRun.ip209551 ⟨by decide,by decide,rfl⟩ ptr (by decide +kernel) (by decide) rfl rfl ?_
  refine storeWord (next := 0x209565) 12 NetRun.ip20955b ⟨by decide,by decide,rfl⟩ ptr (by decide +kernel) (by decide) rfl rfl ?_
  exact .done ⟨rfl,rfl,rfl⟩

theorem writeCmd (ip : y.pc = 0x20957d)
    (ptr : 0x1604000#64 + y.regs[0] = Tx.descriptorAtRank p) :
    Route w p 1 y (fun z => z.pc = 0x209583 ∧ z.regs = y.regs ∧
      z.ram = memStore y.ram (Tx.descriptorAtRank p) (y.regs[1].setWidth 32)) := by
  have addr : y.regs[0] + 0x1604000#64 = Tx.descriptorAtRank p :=
    (BitVec.add_comm _ _).trans ptr
  refine Program.dma ?_ NetRun.ip20957d ip ?_ ?_ fun _ => .done ?_
  · exact ⟨by decide,by decide,rfl⟩
  · change Inside Direct.FlowCert.Dma (y.regs[0]+0x1604000#64) 4
    rw [addr]
    exact (firstWord p).mono fun _ h => inputDma h.input
  · intro sample
    change Exact (Log p) (.store (y.regs[0]+0x1604000#64) (y.regs[1].setWidth 32))
    rw [addr]
    exact NetRun.Send.Checked.logged (firstWord p) _
  · refine ⟨?_,rfl,?_⟩
    · change y.pc+6 = _
      rw [ip]
      rfl
    · change memStore y.ram (y.regs[0]+0x1604000#64) (y.regs[1].setWidth 32) = _
      rw [addr]

theorem descriptor (ip : y.pc = 0x209547)
    (ptr : 0x1604000#64 + y.regs[0] = Tx.descriptorAtRank p)
    (h : Caller x y) (tail : Tail p y.ram) : Route w p 9 y (Written p x y) := by
  refine (writeMeta (w := w) ip ptr).bind (k := 6) ?_
  rintro a ⟨pc,regs,mem⟩
  have fr : Frame Inputs y.ram a.ram := by rw [mem]; exact initialized_frame y.ram p
  have mid : Route w p 5 a (Command p x a) :=
    .ofDirect (control pc (h.afterStore regs fr) (tail.frame fr))
  refine mid.bind (k := 1) fun b cmd => ?_
  have ptr' : 0x1604000#64 + b.regs[0] = Tx.descriptorAtRank p := by
    rw [cmd.ptr,regs,ptr]
  apply (writeCmd (w := w) cmd.pc ptr').weaken
  rintro z ⟨last,rs,eq⟩
  have keep : Frame Inputs b.ram z.ram := by
    rw [eq]
    exact inputFrame _ _ (firstWord p)
  refine ⟨last,cmd.call.afterStore rs keep,?_,?_⟩
  · apply Tail.frame _ keep
    rw [cmd.mem]
    exact tail.frame fr
  · rw [eq,cmd.ctrl,cmd.mem,mem]
    rfl

theorem prepareFramed (ip : y.pc = 0x20953d) (h : Caller x y) (tail : Tail p y.ram) :
    Route w p 16 y (fun z => Prepared p x z ∧ Frame Untouched y.ram z.ram) := by
  have pick : Route w p 2 y (NetRun.Send.Selected p x y) := .ofDirect (select ip h tail)
  refine pick.bind (k := 14) fun a sel => ?_
  have word : Tail p a.ram := by rw [sel.mem]; exact tail
  refine (descriptor (w := w) sel.pc sel.ptr sel.call word).bind (k := 5) fun b wr => ?_
  have inc : Route w p 5 b (AtBell p x b) := .ofDirect (advance wr.pc wr.call wr.tail)
  apply inc.weaken
  intro z bell
  have fr : Frame Untouched y.ram z.ram := by
    rw [bell.mem,← sel.mem]
    exact (wr.inputs.mono fun _ hp => hp.1).trans ((advance_frame p b.ram).mono fun _ hp => hp.2)
  refine ⟨⟨bell.pc,bell.rcx,bell.eax,bell.call,bell.tail,?_⟩,fr⟩
  have fields : Direct.EgressRun.Fields b.ram p (Direct.EgressRun.command p (x.regs[2].setWidth 32)) := by
    rw [wr.ram]
    exact Direct.EgressRun.fill _ _ _
  apply fields.frame
  rw [bell.mem]
  refine (advance_frame p b.ram).mono ?_
  intro q hp
  unfold DmaRun.InputByte at hp
  unfold Window
  omega

theorem prepare (ip : y.pc = 0x20953d) (h : Caller x y) (tail : Tail p y.ram) :
    Route w p 16 y (Prepared p x) :=
  (prepareFramed (w := w) ip h tail).weaken fun _ r => r.1

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx.Descriptor
