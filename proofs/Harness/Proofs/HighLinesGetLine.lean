import Harness.Proofs.HighLinesLoop
import Harness.Proofs.HighLinesStack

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

theorem lineObserved (o : Observation A) (read : TakeAtDepth A strict) : GetLineAtDepth A strict := by
  intro n z s ra xs k visit can p deep limit safe dest space r ct bound
  obtain ⟨a,pa,walk,same,da,fa,sp,dist,ka⟩ := lineEnter p
  obtain ⟨b,pb,kb,zero,base,pos⟩ := lineSetup pa.here
  have spb : stackPtr b = stackPtr a := kb 4 (by decide)
  have q := pa.after (.same pb.mem) pb.ready pb.ip spb
  have d := inputDeltaTLS (da.join (.same pb.mem)) (fa.then (Secure.flags_same pb.mem))
  have h : LineState b 0x2204 [] xs k :=
    ⟨⟨⟨q.mapped,q.wide,q.ready,q.rip,q.bank.free,trivial⟩,q.high,q.acc⟩,
      space.move d.change,⟨pos,base,by intro j lt; simp at lt,by decide⟩,by simp,d.ahead r,
      by rw [metaCount,d.load (by decide) (by decide)]; exact ct,bound,zero⟩
  rcases o.move visit (walk.join pb.safe) (by rw [pb.ip]; exact A.localPC _ (by decide) (by decide))
    (same.trans (unchanged pb.mem)) (by rw [p.rip,pb.ip]; decide) with cut | ⟨i,ni,vi,aSpan⟩
  · exact .inl cut
  have loopRoom : Room strict b 5240 := roomDown deep (by rw [spb]; exact dist)
  rcases lineLoopTrace (i := 8193) o read vi (A.keep can (same.trans (unchanged pb.mem))) loopRoom h rfl with
    cut | ⟨j,y,u,bs,ans,rest,count,seg,site,model,clean,value,ok⟩
  · exact .inl (A.extend aSpan cut)
  have step := seg.change
  have span := A.prepend aSpan seg.span
  have ret := pointNext q site step.delta.change (Nat.le_refl _) step.sp
  obtain ⟨t,w,ready,ip,st,m,out,bx,r14,r15,bp,keep⟩ := lineLeave ret limit safe
  have du := step.delta
  rw [spb] at du
  have final := ((d.widen (show inBuf.toNat ≤ afterLine by decide) (Nat.le_refl _)).join
    (du.widen (Nat.le_refl _) (by omega))).join (InputDelta.refl m)
  rcases o.back seg.visit w (by rw [ip]; exact dest) (unchanged m) with
    cut | ⟨l,jl,vl,cSpan,_⟩
  · exact .inl (A.extend span cut)
  have ij := seg.le
  refine .inr ⟨l,y,t,ans,rest,count,bs,by omega,vl,
    fun good => A.keep (seg.resume good) (unchanged m),seg.prior,
    ⟨⟨bs,model⟩,ready,ip,by rw [st,step.sp,spb,sp],?_,final,?_,?_⟩,
    A.append span cSpan,clean,model⟩
  · intro j hj
    simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with e|e|e|e|e|e <;> subst j
    · exact bx
    · exact bp
    · rw [keep 12 (by decide),step.regs 12 (by decide),kb 12 (by decide),ka 12 (by decide)]
    · rw [keep 13 (by decide),step.regs 13 (by decide),kb 13 (by decide),ka 13 (by decide)]
    · exact r14
    · exact r15
  · rw [out,dword,value]
    cases ans <;> rfl
  · intro line eq
    exact (ok line eq).same m

theorem getLineTrace (o : Ordinary A) (read : TakeTrace A) : GetLineTrace A := by
  intro n z s ra xs i v can p
  have sub : TakeAtDepth A false := by
    intro j y t ar ys entry canRead point _
    exact read entry canRead point
  exact lineObserved (Or.inl o) sub v can p trivial

theorem protectedReads : ProtectedReads := by
  intro A o read
  have obs : Observation A := Or.inr o
  have byte : ProtectedTakeTrace A := takeObserved (strict := true) obs read
  exact ⟨lineObserved obs byte,byte⟩

theorem physicalReads (app : AppRead.Walk) : PhysicalReads := by
  intro r ed k t cfg pin h view tls key forms dispatch returns
  have o := ordinary (cfg := cfg) h view forms
  have read : ReadTrace (cursorOnly r k t cfg) :=
    readTrace (cfg := cfg) app pin h view tls key forms dispatch returns
  have byte : TakeTrace (cursorOnly r k t cfg) := takeTrace o read
  exact ⟨getLineTrace o byte,byte⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighLines
