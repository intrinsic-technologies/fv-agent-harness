import Harness.Proofs.HighLinesCount
import Harness.Proofs.HighLinesTest
import Harness.Proofs.HighLinesTake

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.PacketFilter
open _root_.Harness.Spec.Headline _root_.Harness.Proofs.Headline.Transport
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open Http Http.Cpu
open ServiceElf.Ops
open Secure (Point Delta ReadDelta globalEnd)

variable {strict : Bool} {A : Journal} {n : Nat} {z : Socket} {s t u : Slot.CPU}
  {ra : Word} {xs ys : Bytes}

variable {pre : Bytes} {i j k : Nat} {c : UInt8} {byte : Option UInt8}

structure LineChange (s t : Slot.CPU) : Prop where
  sp : stackPtr t = stackPtr s
  delta : InputDelta s t afterLine (stackPtr s).toNat
  regs : ∀ r ∈ ([5,12,13] : List Reg), gpr t r = gpr s r

theorem LineChange.then (a : LineChange s t) (b : LineChange t u) :
    LineChange s u := by
  have d := b.delta
  rw [a.sp] at d
  exact ⟨b.sp.trans a.sp,a.delta.join d,
    fun j mem => (b.regs j mem).trans (a.regs j mem)⟩

theorem LineChange.pure (d : InputDelta s t afterLine (stackPtr s).toNat)
    (g : ∀ r ∈ ([4,5,12,13] : List Reg), gpr t r = gpr s r) : LineChange s t :=
  ⟨g 4 (by decide),d,fun r mem => g r (List.mem_cons_of_mem 4 mem)⟩

theorem LineChange.later (h : LineChange s t) (p : ProtectedPath t u i)
    (g : ∀ r ∈ ([4,5,12,13] : List Reg), gpr u r = gpr t r) : LineChange s u := by
  exact h.then (.pure (.refl p.mem) g)

theorem checkCount (q : LineState s 0x2204 pre xs k) :
    ∃ t, ProtectedWalk s t ∧ SameTransport s t ∧ LineChange s t ∧ At t (if k ≥ 65536 then 0x2254 else 0x2219) ∧
      gpr t 3 = 0 ∧ (k < 65536 → LineState t 0x2219 pre xs (k+1)) := by
  obtain ⟨t,r⟩ := Http.Cpu.HighLinesMachine.incrementCount q.point.here q.space q.count q.limit
  have d : InputDelta s t afterLine (stackPtr s).toNat := .localStore r.change (by decide)
    (by decide) (Nat.le_trans (by decide) q.point.top)
  have z := (r.regs 3 (by decide)).trans q.zero
  refine ⟨t,r.path,.above r.change (by decide),.pure d (fun j hj => r.regs j
    ((show ∀ j ∈ ([4,5,12,13] : List Reg), j ∉ ([0] : List Reg) by decide) j hj)),
    r.here,z,?_⟩
  intro ok
  have a := r.here
  rw [ite_eq_right (Nat.not_le.mpr ok)] at a
  have fit := q.slot.room
  have high := q.space.line.bound
  exact ⟨pointNext q.point a d.change (Nat.le_refl _) (r.regs 4 (by decide)),
    q.space.move r.change,⟨(r.regs 15 (by decide)).trans q.slot.pos,
      (r.regs 14 (by decide)).trans q.slot.base,
      r.change.higher q.slot.old (by decide) (by omega),fit⟩,q.clean,
    keepAhead q.ahead r.change (by decide) (by decide),r.count,ok,z⟩

structure GotByte (s t : Slot.CPU) (j : Nat) (pending : Bytes)
    (byte : Option UInt8) (rest : Bytes) : Prop where
  here : At t j
  sp : stackPtr t = stackPtr s
  kept : Kept s t
  delta : InputDelta s t metaPtr.toNat (stackPtr s).toNat
  ahead : ∀ x, byte = some x → ReadAhead t rest
  result : gpr t 0 = readWord byte

theorem GotByte.count (g : GotByte s t j xs byte ys) : metaCount t = metaCount s := by
  unfold metaCount
  rw [g.delta.load (Nat.le_refl _) (by decide)]

theorem GotByte.change (h : GotByte s t j xs byte ys) : LineChange s t :=
  ⟨h.sp,h.delta.widen (by decide) (Nat.le_refl _),fun j hj => h.kept j
    ((show ∀ j ∈ ([5,12,13] : List Reg), j ∈ preserved by decide) j hj)⟩

theorem takeFrom (o : Observation A) (read : TakeAtDepth A strict) (v : A.visit n z s)
    (can : A.ready z s) (deep : Room strict s 5240)
    (p : Point s i 14 []) (push : Pushed s t 0x2345 (pcAt j)) (edge : CertStep s t)
    (limit : (pcAt j).toNat < 0x100100000) (safe : SafeReturn (pcAt j)) (dest : A.dest (pcAt j))
    (space : BlockSpace s) (r : ReadAhead s xs) :
    A.cut n ∨ ∃ m y u byte rest bs, n < m ∧ A.visit m y u ∧ ([] ∉ bs → A.ready y u) ∧ y.prior = z.prior ∧
      GotByte s u j xs byte rest ∧ A.span n m bs ∧ (byte.isSome → [] ∉ bs) ∧
      ∀ more metadata, Http.take ⟨xs,bs ++ more,metadata⟩ =
        byte.map fun x => (x, (⟨rest,more,metadata⟩ : Http.Input)) := by
  obtain ⟨q,_,_,dist⟩ := p.push push
  have entry : Point t 0x2345 13 [pcAt j] :=
    ⟨⟨q.mapped,q.wide,q.ready,q.rip,q.bank.free,q.bank.used.1,q.bank.top,trivial⟩,
      q.high,q.acc⟩
  have ch := Binary.store push.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← push.sp] at ch
  have above := q.top
  have data := keepAhead r ch (Nat.le_trans (by decide) above) (Nat.le_of_lt (stackPtr t).isLt)
  rcases o.run v (pushWalk p push edge) (by rw [push.rip]; exact A.localPC _ (by decide) (by decide))
    (pushedSame p push) with cut | ⟨l,le,vl,aSpan,_⟩
  · exact .inl cut
  rcases read vl (A.keep can (pushedSame p push)) entry (roomDown (e := 5232) deep dist)
    (Nat.lt_of_lt_of_le limit p.wide) safe dest (space.move ch) data with
    cut | ⟨m,y,u,b,rest,bs,lt,vm,resume,prior,h,bSpan,clean,model⟩
  · exact .inl (A.extend aSpan cut)
  have d := (InputDelta.stack (lo := metaPtr.toNat) ch above
    (show _ ≤ (stackPtr s).toNat by change (stackPtr t).toNat+8 ≤ _; omega)).join
    (h.delta.widen (Nat.le_refl _) (by omega))
  exact .inr ⟨m,y,u,b,rest,bs,by omega,vm,resume,prior,⟨
    ⟨p.toFrame.next d.change (by decide),h.ready,p.wide,h.rip⟩,
    by rw [h.sp,push.sp,pushAddr,BitVec.sub_add_cancel],thenKept (singleKept push.keep) h.kept,
    d,h.ahead,h.result⟩,A.prepend aSpan bSpan,clean,model⟩

theorem fetchByte (o : Observation A) (read : TakeAtDepth A strict) (v : A.visit n z s)
    (can : A.ready z s) (deep : Room strict s 5240) (q : LineState s 0x2219 pre xs k) :
    A.cut n ∨ ∃ m y t, ∃ b : Option UInt8, ∃ ys bs, n < m ∧ A.visit m y t ∧ ([] ∉ bs → A.ready y t) ∧ y.prior = z.prior ∧
      A.span n m bs ∧ (b.isSome → [] ∉ bs) ∧ LineChange s t ∧ At t (charSite b) ∧ gpr t 3 = 0 ∧
      (∀ more, Http.take ⟨xs,bs ++ more,k⟩ = b.map fun x => (x, (⟨ys,more,k⟩ : Http.Input))) ∧
      (∀ x, b = some x → LineState t (charSite b) pre ys k ∧ gpr t 0 = readWord b) := by
  obtain ⟨a,call⟩ := q.point.here.call q.point.bank.room 0x2345 0x221e 0x127
    (pinned2219 q.point.wide) rfl rfl (by decide)
  have edge := CertStep.ofStep q.point.here (op2219 q.point.wide) ⟨q.point.rip,q.point.bank.room⟩
    (pinned2219 q.point.wide) (by decide) (by rw [call.rip]; decide) call.step
  rcases takeFrom o read v can deep q.point call edge (by decide) (by decide)
    (A.localPC _ (by decide) (by decide)) q.space.block q.ahead with
    cut | ⟨l,y,u,b,rest,bs,lt,vl,resume,prior,g,span,clean,out⟩
  · exact .inl cut
  obtain ⟨t,p,keep⟩ := Http.Cpu.HighLinesMachine.lineTest g.here g.result
  have dest : A.dest t.RIP := by
    rw [p.ip]
    cases b with
    | none => exact A.localPC 0x2254 (by decide) (by decide)
    | some c =>
      simp only [charSite]
      split
      · exact A.localPC _ (by decide) (by decide)
      split <;> exact A.localPC _ (by decide) (by decide)
  rcases o.run vl p.safe dest (unchanged p.mem) with cut | ⟨m,le,vm,tail,_⟩
  · exact .inl (A.extend span cut)
  have h := g.change.later p (fun j hj => keep j
    ((show ∀ j ∈ ([4,5,12,13] : List Reg), j ∉ ([1] : List Reg) by decide) j hj))
  have z := (keep 3 (by decide)).trans ((g.kept 3 (by decide)).trans q.zero)
  refine .inr ⟨m,y,t,b,rest,bs,by omega,vm,fun clean => A.keep (resume clean) (unchanged p.mem),
    prior,A.append span tail,clean,h,p.toAt,z,fun more => out more k,?_⟩
  intro x eq
  have fit := q.slot.room
  have old := g.delta.resident q.slot.old (by decide)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt fit) _) (by decide))
  refine ⟨⟨pointNext q.point p.toAt h.delta.change (Nat.le_refl _) h.sp,
    q.space.move h.delta.change,⟨?_,?_,by rw [p.mem]; exact old,fit⟩,q.clean,?_,?_,q.limit,z⟩,
    (keep 0 (by decide)).trans g.result⟩
  · rw [keep 15 (by decide),g.kept 15 (by decide),q.slot.pos]
  · rw [keep 14 (by decide),g.kept 14 (by decide),q.slot.base]
  · have e : Http.Cpu.current t = Http.Cpu.current u := by rw [Http.Cpu.current,p.mem]; rfl
    rw [ReadAhead,e]
    exact (g.ahead x eq).same p.mem
  · rw [metaCount,p.mem]; exact g.count.trans q.count

theorem advanceLine (q : LineState s 0x2230 pre xs k)
    (byte : gpr s 0 = readWord (some c)) (yes : lineChar c = true) :
    ∃ t, ProtectedWalk s t ∧ SameTransport s t ∧ LineChange s t ∧ At t (if pre.length+1 = 8193 then 0x2254 else 0x2204) ∧
      gpr t 3 = 0 ∧ (pre.length+1 < 8193 → LineState t 0x2204 (pre++[c]) xs k) := by
  obtain ⟨a,pa,st⟩ := writeLine q.slot q.point.here q.space byte
  have wr := q.space.line.bytes _ q.slot.room
  rw [← q.slot.addr] at wr
  have edge := CertStep.ofStep q.point.here (op2230 q.point.wide) ⟨q.point.rip,wr⟩
    (pinned2230 q.point.wide) (by decide) (by rw [pa.ip]; decide) st.next
  have written := bufferStep edge pa.ip st.change (by
    have addr := q.space.line.address q.slot.room
    have room := q.slot.room
    have fits : lineBuf.toNat + 8193 ≤ Launch.Machine.dstAddr.toNat := by decide
    change (bump lineBuf pre.length).toNat + 1 ≤ _
    omega) (by
    rw [q.space.line.address q.slot.room]
    exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have same : SameTransport s a := .above st.change (by
    rw [q.space.line.address q.slot.room]
    exact Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have w := lineWritten q.slot q.space q.point.top q.ahead st
  obtain ⟨t,pt,keep,pos⟩ := Http.Cpu.HighLinesMachine.nextLineSlot pa (by rw [st.regs,q.slot.pos]) q.slot.room
  have step : LineChange s t := (LineChange.pure w.delta
    (fun r _ => congrFun st.regs r)).later pt (fun j hj => keep j
      ((show ∀ j ∈ ([4,5,12,13] : List Reg), j ∉ ([15] : List Reg) by decide) j hj))
  have z : gpr t 3 = 0 := by rw [keep 3 (by decide),st.regs,q.zero]
  refine ⟨t,written.join pt.safe,same.trans (unchanged pt.mem),step,pt.toAt,z,?_⟩
  intro lt
  rw [ite_eq_right (Nat.ne_of_lt lt)] at pt
  have nz : c ≠ 0 := by intro eq; rw [eq] at yes; contradiction
  have curr : Http.Cpu.current t = Http.Cpu.current a := by rw [Http.Cpu.current,pt.mem]; rfl
  exact ⟨pointNext q.point pt.toAt step.delta.change (Nat.le_refl _) step.sp,
    q.space.move step.delta.change,⟨by rw [List.length_append,List.length_singleton,pos],
      by rw [keep 14 (by decide),st.regs,q.slot.base],by rw [pt.mem]; exact w.data,
      by rw [List.length_append,List.length_singleton]; exact lt⟩,
    by simp [q.clean,Ne.symm nz],by rw [ReadAhead,curr]; exact w.ahead.same pt.mem,
    by rw [metaCount,pt.mem]; exact w.count.trans q.count,q.limit,z⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
