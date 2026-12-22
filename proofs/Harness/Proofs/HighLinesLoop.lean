import Harness.Proofs.HighLinesStep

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

variable {m l : Nat} {y w : Socket} {bs ds : List Bytes} {f : Http.Cpu.Parser Bytes}

structure LineSegment (A : Journal) (n : Nat) (z : Socket) (s : Slot.CPU)
    (m : Nat) (y : Socket) (t : Slot.CPU) (bs : List Bytes) : Prop where
  le : n ≤ m
  visit : A.visit m y t
  resume : [] ∉ bs → A.ready y t
  prior : y.prior = z.prior
  span : A.span n m bs
  change : LineChange s t

theorem LineSegment.join (a : LineSegment A n z s l w t bs) (b : LineSegment A l w t m y u ds)
    (ok : [] ∉ bs) : LineSegment A n z s m y u (bs ++ ds) :=
  ⟨Nat.le_trans a.le b.le,b.visit,
    fun clean => b.resume (fun hit => clean (List.mem_append_right _ hit)),b.prior.trans a.prior,A.join a.span b.span (.inl ok),
    a.change.then b.change⟩

def LoopExit (A : Journal) (n : Nat) (z : Socket) (s : Slot.CPU) (pre xs : Bytes) (k : Nat)
    (f : Http.Cpu.Parser Bytes) : Prop :=
  A.cut n ∨ ∃ m y t bs ans rest count, LineSegment A n z s m y t bs ∧ At t 0x2254 ∧
    Matches f xs k bs ans rest count ∧ (ans.isSome → [] ∉ bs) ∧
    gpr t 3 = (if ans.isSome then 1 else 0) ∧
    ∀ line, ans = some line → LineData t (pre ++ line) rest count

theorem LineSegment.reject (r : LineSegment A n z s m y t bs) (p : At t 0x2254) (zero : gpr t 3 = 0)
    (fail : ∀ more, f ⟨xs,bs ++ more,k⟩ = none) : LoopExit A n z s pre xs k f :=
  .inr ⟨m,y,t,bs,none,[],0,r,p,fail,by simp,zero,fun _ e => by contradiction⟩

theorem LineSegment.recur (r : LineSegment A n z s m y t bs) (clean : [] ∉ bs)
    (lt : k < 65536)
    (taken : ∀ more, Http.take ⟨xs,bs ++ more,k+1⟩ = some (c,⟨ys,more,k+1⟩))
    (notCR : c ≠ 13) (ok : lineChar c = true)
    (q : LoopExit A m y t (pre++[c]) ys (k+1) (lineLoop i)) :
    LoopExit A n z s pre xs k (lineLoop (i+1)) := by
  rcases q with cut | ⟨l,w,u,ds,ans,rest,count,h,a,model,tail,v,data⟩
  · exact .inl (A.extend r.span cut)
  refine .inr ⟨l,w,u,bs ++ ds,ans.map (c :: ·),rest,count,r.join h clean,a,?_,?_,?_,?_⟩
  · intro more
    rw [List.append_assoc,lineLoop]
    dsimp only
    rw [ite_eq_right (Nat.not_le.mpr lt),taken]
    simp only [ite_eq_right notCR,ok,ite_true,model more]
    cases ans <;> rfl
  · intro someLine
    have present : ans.isSome := by cases ans <;> exact someLine
    simp [clean,tail present]
  · cases ans <;> exact v
  · intro line eq
    obtain ⟨tail,found,rfl⟩ := Option.map_eq_some_iff.mp eq
    simpa only [List.append_assoc,List.singleton_append] using data tail found

theorem endCR (o : Observation A) (read : TakeAtDepth A strict) (visit : A.visit n z s)
    (can : A.ready z s) (deep : Room strict s 5240)
    (q : LineState s 0x2242 pre xs k) : LoopExit A n z s pre xs k lf := by
  obtain ⟨a,pa,st⟩ := terminateLine q.slot q.point.here q.space
  have wr := q.space.line.bytes _ q.slot.room
  rw [← q.slot.addr] at wr
  have edge := CertStep.ofStep q.point.here (op2242 q.point.wide) ⟨q.point.rip,wr⟩
    (pinned2242 q.point.wide) (by decide) (by rw [pa.ip]; decide) st.next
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
  have step : LineChange s a := .pure w.delta (fun j _ => congrFun st.regs j)
  have p := pointNext q.point pa w.delta.change (Nat.le_refl _) step.sp
  rcases o.run visit written (by rw [pa.ip]; exact A.localPC _ (by decide) (by decide)) same
    with cut | ⟨i,ni,vi,aSpan,_⟩
  · exact .inl cut
  obtain ⟨b,call⟩ := p.here.call p.bank.room 0x2345 0x224c 0xf9
    (pinned2247 p.wide) rfl rfl (by decide)
  have callEdge := CertStep.ofStep p.here (op2247 p.wide) ⟨p.rip,p.bank.room⟩
    (pinned2247 p.wide) (by decide) (by rw [call.rip]; decide) call.step
  rcases takeFrom o read vi (A.keep can same) (roomEq deep step.sp) p call callEdge (by decide) (by decide)
    (A.localPC _ (by decide) (by decide)) (q.space.block.move w.delta.change) w.ahead with
    cut | ⟨j,y,v,byte,rest,bs,ij,vj,resume,prior,g,bSpan,clean,out⟩
  · exact .inl (A.extend aSpan cut)
  have span := A.prepend aSpan bSpan
  obtain ⟨t,pt,keep,ans⟩ := Http.Cpu.HighLinesMachine.lineFeedTest g.here g.result
  rcases o.run vj pt.safe (by rw [pt.ip]; exact A.localPC _ (by decide) (by decide))
    (unchanged pt.mem) with cut | ⟨m,jm,vm,cSpan,_⟩
  · exact .inl (A.extend span cut)
  have h := (step.then g.change).later pt (fun j hj => keep j
    ((show ∀ j ∈ ([4,5,12,13] : List Reg), j ∉ ([3] : List Reg) by decide) j hj))
  have seg : LineSegment A n z s m y t bs :=
    ⟨by omega,vm,fun good => A.keep (resume good) (unchanged pt.mem),prior,A.append span cSpan,h⟩
  by_cases good : byte = some 10
  · subst byte
    rw [ite_eq_left rfl] at ans
    refine .inr ⟨m,y,t,bs,some [],rest,k,seg,pt.toAt,?_,clean,ans,?_⟩
    · intro more
      rw [lf,out]; rfl
    intro line eq
    cases eq
    rw [List.append_nil]
    have len : (pre ++ [0]).length ≤ 8193 := by
      rw [List.length_append,List.length_singleton]; exact q.slot.room
    have r := q.space.move h.delta.change
    refine ⟨⟨⟨fun j lt => r.read j (Nat.lt_of_lt_of_le lt len),?_⟩,q.clean⟩,q.slot.room,
      ?_,?_,q.limit⟩
    · rw [pt.mem]
      exact g.delta.resident w.data (by decide) (Nat.le_trans (Nat.add_le_add_left len _) (by decide))
    · have curr : Http.Cpu.current t = Http.Cpu.current v := by rw [Http.Cpu.current,pt.mem]; rfl
      rw [ReadAhead,curr]
      exact (g.ahead _ rfl).same pt.mem
    · rw [metaCount,pt.mem]
      exact g.count.trans (w.count.trans q.count)
  rw [ite_eq_right good] at ans
  apply seg.reject pt.toAt ans
  intro more
  rw [lf,out]
  cases byte with
  | none => rfl
  | some b =>
    have ne : b ≠ 10 := fun e => good (congrArg some e)
    simp [ne]

theorem lineLoopTrace (o : Observation A) (read : TakeAtDepth A strict) (visit : A.visit n z s)
    (can : A.ready z s) (deep : Room strict s 5240)
    (q : LineState s 0x2204 pre xs k) (size : pre.length + i = 8193) :
    LoopExit A n z s pre xs k (lineLoop i) := by
  induction i generalizing n z s pre xs k with
  | zero => have := q.slot.room; omega
  | succ i ih =>
    obtain ⟨a,walk,same,h,site,zero,next⟩ := checkCount q
    have dest : A.dest a.RIP := by
      rw [site.ip]
      split <;> exact A.localPC _ (by decide) (by decide)
    rcases o.run visit walk dest same with cut | ⟨j,nj,vj,aSpan,_⟩
    · exact .inl cut
    by_cases limit : k ≥ 65536
    · rw [ite_eq_left limit] at site
      have r : LineSegment A n z s j z a [] := ⟨nj,vj,fun _ => A.keep can same,rfl,aSpan,h⟩
      exact r.reject site zero (by intro more; rw [lineLoop]; exact ite_eq_left limit)
    have lt : k < 65536 := Nat.lt_of_not_ge limit
    rcases fetchByte o read vj (A.keep can same) (roomEq deep h.sp) (next lt) with
      cut | ⟨l,w,b,byte,rest,bs,jl,vl,resume,prior,bSpan,clean,hb,pc,zero,taken,data⟩
    · exact .inl (A.extend aSpan cut)
    have r : LineSegment A n z s l w b bs := ⟨by omega,vl,resume,prior,A.prepend aSpan bSpan,h.then hb⟩
    cases byte with
    | none =>
      apply r.reject pc zero
      intro more
      rw [lineLoop]
      dsimp only
      rw [ite_eq_right limit,taken]; rfl
    | some c =>
      have nonempty := clean rfl
      obtain ⟨q',byte⟩ := data c rfl
      by_cases cr : c = 13
      · subst c
        rcases endCR o read vl (resume nonempty) (roomEq deep r.change.sp) q' with
          cut | ⟨m,y,t,ds,ans,ys,count,u,pt,model,tail,val,good⟩
        · exact .inl (A.extend r.span cut)
        refine .inr ⟨m,y,t,bs ++ ds,ans,ys,count,r.join u nonempty,pt,?_,?_,val,good⟩
        · intro more
          rw [List.append_assoc,lineLoop]
          dsimp only
          rw [ite_eq_right limit,taken]
          exact model more
        · intro success
          simp [nonempty,tail success]
      rw [charSite,ite_eq_right cr] at q' pc
      by_cases yes : lineChar c = true
      · rw [ite_eq_left yes] at q'
        obtain ⟨t,path,mem,st,pt,v,go⟩ := advanceLine q' byte yes
        have endpoint : A.dest t.RIP := by
          rw [pt.ip]
          split <;> exact A.localPC _ (by decide) (by decide)
        rcases o.run vl path endpoint mem with cut | ⟨m,lm,vm,cSpan,_⟩
        · exact .inl (A.extend r.span cut)
        have step : LineSegment A n z s m w t bs :=
          ⟨by omega,vm,fun ok => A.keep (resume ok) mem,prior,A.append r.span cSpan,r.change.then st⟩
        by_cases last : pre.length+1 = 8193
        · rw [ite_eq_left last] at pt
          have eq : i = 0 := by omega
          subst i
          apply step.reject pt v
          intro more
          rw [lineLoop]
          dsimp only
          rw [ite_eq_right limit,taken]
          simp only [Option.map_some,ite_eq_right cr,yes,ite_true] <;> rfl
        exact step.recur nonempty lt taken cr yes
          (ih vm (step.resume nonempty) (roomEq deep step.change.sp) (go (by omega)) (by rw [List.length_append,List.length_singleton]; omega))
      rw [ite_eq_right yes] at pc
      apply r.reject pc zero
      intro more
      rw [lineLoop]
      dsimp only
      rw [ite_eq_right limit,taken]
      simp only [Option.map_some,ite_eq_right cr,ite_eq_right yes]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
