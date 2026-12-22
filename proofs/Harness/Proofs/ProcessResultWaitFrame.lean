import Harness.Proofs.ProcessResultWaitCode
import Harness.Proofs.ProcessResultWaitPartial
import Harness.Proofs.ProcessResultsRunWait

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

namespace JobChannel.HTTPS.Agent.ProcessResults.Run.WaitReplay
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline
open _root_.JobChannel.Harness
open ToolsEffects (body1c35 body1c35Found)

structure Holding (a : Tools.Action) (s t : CPU) (pc : Nat) (child : Int) (out : Bytes) : Prop where
  parent : Parent a s t pc
  pid : (gpr t 14).toInt = child
  count : (gpr t 3).toNat = out.length
  bound : out.length ≤ ResultIO.captureLimit
  bytes : Resident t.external 0x100042350 out

structure Prepared (a : Tools.Action) (s t : CPU) (pc : Nat) (child : Int) (out : Bytes) : Prop
    extends Holding a s t pc child out where
  ptr : gpr t 6 = gpr t 5 + (-128#64)

structure Waiting (a : Tools.Action) (s t : CPU) (child : Int) (out : Bytes) : Prop
    extends Prepared a s t 0x1d2d child out where
  nr : gpr t 0 = 24
  who : gpr t 7 = gpr t 14
  flags : gpr t 2 = 0
  usage : gpr t 10 = 0

variable {s t u : CPU} {a : Tools.Action} {f : Frame} {pc next : Nat}
  {child : Int} {out : Bytes} {r : KernelRun} {k n : Nat} {e : ResultIO.Event}

theorem Holding.site (h : Holding a s t pc child out) : Binary.Site body1c35 t pc :=
  ⟨h.parent.ready,h.parent.ip,wide,h.parent.buf.image.code body1c35Found⟩

theorem Holding.move (h : Holding a s t pc child out) (entry : Entry s f a)
    (ready : ReadyToStep u) (ip : u.RIP = pcAt next)
    (delta : Changed t.external u.external (SpanAt (gpr t 5 + (-128#64)) 4))
    (sp : stackPtr u = stackPtr t) (bp : gpr u 5 = gpr t 5)
    (pid : gpr u 14 = gpr t 14) (count : gpr u 3 = gpr t 3) :
    Holding a s u next child out := by
  have room := entry.space
  unfold StackRoom at room
  have base := (h.parent.statusPtr entry).1
  have low : ∀ i, SpanAt (gpr t 5 + (-128#64)) 4 i → 0x103ef0000 ≤ i := by
    unfold SpanAt
    intros
    omega
  have size : (ToolsArgs.outputs a).first.length ≤ 256 := by
    have good := (Tools.canonical (Tools.prepare_safe entry.prepared).first.2).2.1
    change (a.first.bytes ++ [0]).length ≤ 256
    rw [List.length_append]
    change a.first.bytes.length + 1 ≤ 256
    omega
  have bound : out.length ≤ 16256 := h.bound
  have pathBase : (0x10002c0d0 : Word).toNat = 0x10002c0d0 := rfl
  have bufBase : (0x100042350 : Word).toNat = 0x100042350 := rfl
  have saved : SavedSlots s u := by
    have prior := h.parent.toSavedSlots
    refine prior.trans (.ofChange (prior.room entry.space) sp delta ?_)
    rw [prior.sp]
    unfold SpanAt
    intros
    omega
  refine ⟨⟨saved,ready,ip,
      h.parent.buf.move delta (fun i hi => Nat.le_trans (by decide) (low i hi)),?_,?_⟩,
    ?_,?_,h.bound,?_⟩
  · rw [bp,sp,h.parent.bp]
  · exact delta.bytes h.parent.path (by omega) (by intro i _ _ hit; have := low i hit; omega)
  · rw [pid,h.pid]
  · rw [count,h.count]
  · exact delta.bytes h.bytes (by omega) (by intro i _ _ hit; have := low i hit; omega)

theorem beginWait (entry : Entry s f a) (h : Holding a s t 0x1d10 child out) :
    ∃ u, ProcessTools.Path ProcessTools.OffGate t u ∧ Prepared a s u 0x1d20 child out := by
  have addr := h.parent.statusPtr entry
  have low := entry.low
  obtain ⟨u,path,site,delta,regs,_⟩ :=
    initStatus h.site h.parent.buf.image addr.2.2 (by rw [addr.1]; omega)
  have keep (d : Reg) (ne : d ≠ 6) : gpr u d = gpr t d := by
    rw [regs,setReg,ite_eq_right ne]
  refine ⟨u,pumpRoute path,h.move entry site.ready site.rip delta
    (keep 4 (by decide)) (keep 5 (by decide)) (keep 14 (by decide)) (keep 3 (by decide)),?_⟩
  rw [keep 5 (by decide),regs] <;> rfl

theorem issue (entry : Entry s f a) (h : Prepared a s t 0x1d20 child out) :
    ∃ u, ToolsTrace.Cursor body1c35 t u 0x1d2d ∧ Waiting a s u child out := by
  obtain ⟨u,path,nr,who,flags,usage,keep⟩ := arguments h.toHolding.site
  have delta : Changed t.external u.external (SpanAt (gpr t 5 + (-128#64)) 4) := by
    rw [path.mem]; exact .refl
  refine ⟨u,path,⟨h.toHolding.move entry path.ready path.rip delta
      (keep 4 (by decide)) (keep 5 (by decide)) (keep 14 (by decide)) (keep 3 (by decide)),?_⟩,
    nr,who.trans (keep 14 (by decide)).symm,flags,usage⟩
  rw [keep 6 (by decide),keep 5 (by decide),h.ptr]

theorem Waiting.span (h : Waiting a s t child out) :
    destinations t = SpanAt (gpr t 5 + (-128#64)) 4 := by
  funext i
  rw [destinations,h.nr,h.ptr] <;> rfl

theorem Waiting.request (h : Waiting a s t child out) (entry : Entry s f a) :
    Request t 0x1d2d := by
  refine ⟨h.parent.ready,h.parent.buf.image,h.parent.ip,by decide,?_,?_,?_⟩
  · rw [h.nr]; decide
  · intro bad
    rw [h.nr] at bad
    exact False.elim ((by decide : ¬ ((24#64) = 0 ∨ (24#64) = 1)) bad)
  · intro i hit
    have room := entry.space
    unfold StackRoom at room
    rw [h.span,SpanAt,(h.parent.statusPtr entry).1] at hit
    exact .inr (by omega)

theorem Waiting.call (h : Waiting a s t child out) : PumpCall t := by
  refine ⟨?_,?_,?_⟩
  · rw [h.nr]; decide
  · intro bad
    rw [h.nr] at bad
    exact False.elim ((by decide : ¬ ((24#64) = 0 ∨ (24#64) = 5)) bad)
  · intro bad
    rw [h.nr] at bad
    exact False.elim ((by decide : (24#64) ≠ 30) bad)

theorem Waiting.returned (h : Waiting a s t child out) (entry : Entry s f a)
    (res : Resume r k n e t u 0x1d2d) : Prepared a s u 0x1d2f child out := by
  have delta := res.frame
  rw [h.span] at delta
  have kept := res.kept
  refine ⟨h.toPrepared.toHolding.move entry res.ready res.ip delta
    (kept 4 (by decide) (by decide) (by decide) (by decide))
    (kept 5 (by decide) (by decide) (by decide) (by decide))
    (kept 14 (by decide) (by decide) (by decide) (by decide))
    (kept 3 (by decide) (by decide) (by decide) (by decide)),?_⟩
  rw [kept 6 (by decide) (by decide) (by decide) (by decide),
    kept 5 (by decide) (by decide) (by decide) (by decide),h.ptr]

theorem Waiting.receipt (h : Waiting a s t child out) (entry : Entry s f a) (pos : 0 < child)
    (res : Resume r k n e t u 0x1d2d) :
    ResultIO.Wait r child.toNat e ∧ e.buf r ≠ 0 ∧ e.buf r = (gpr u 5 + (-128#64)).toNat := by
  have rdi : (r.state e.issue).cpu.GPR[7] = gpr t 7 := (res.before.equal.regs.gpr 7).symm
  have rsi : (r.state e.issue).cpu.GPR[6] = gpr t 6 := (res.before.equal.regs.gpr 6).symm
  have rdx : (r.state e.issue).cpu.GPR[2] = gpr t 2 := (res.before.equal.regs.gpr 2).symm
  have r10 : (r.state e.issue).cpu.GPR[10] = gpr t 10 := (res.before.equal.regs.gpr 10).symm
  have buf : e.buf r = (gpr t 5 + (-128#64)).toNat := by rw [ResultIO.Event.buf,rsi,h.ptr]
  refine ⟨⟨?_,?_,?_,r10.trans h.usage⟩,?_,?_⟩
  · rw [ResultIO.Event.nr,res.before.rax,h.nr] <;> rfl
  · rw [ResultIO.Event.fd,rdi,h.who]
    have sign := h.pid
    have size := (gpr t 14).isLt
    rw [BitVec.toInt_eq_toNat_cond] at sign
    split at sign <;> omega
  · rw [ResultIO.Event.len,rdx,h.flags] <;> rfl
  · rw [buf]
    exact (h.parent.statusPtr entry).2.1
  · rw [buf,res.kept 5 (by decide) (by decide) (by decide) (by decide)]

theorem retry (h : Prepared a s t 0x1d2f child out) (again : (gpr t 0).toInt = -11) :
    ∃ u, ToolsTrace.Cursor body1c35 t u 0x1d20 ∧ Prepared a s u 0x1d20 child out := by
  have neg : gpr t 0 = -11 := by rw [← BitVec.toInt_inj]; exact again
  obtain ⟨u,path,regs⟩ := reapDecision h.toHolding.site
  rw [ite_eq_left neg] at path
  refine ⟨u,path,⟨h.parent.after path regs,?_,?_,h.bound,?_⟩,?_⟩
  · rw [regs,h.pid]
  · rw [regs,h.count]
  · rw [path.mem]; exact h.bytes
  · rw [regs,h.ptr]

end JobChannel.HTTPS.Agent.ProcessResults.Run.WaitReplay
