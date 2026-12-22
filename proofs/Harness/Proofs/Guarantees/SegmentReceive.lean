import Harness.Proofs.ProcessTransportRecvLibrary
import Harness.Proofs.Guarantees.SegmentArgs
import Harness.Proofs.Guarantees.SegmentBase
import Harness.Proofs.Guarantees.SegmentWalk
import Harness.Proofs.Guarantees.SegmentClock
import Harness.Proofs.ProcessTransportRecvSafeTail
import Harness.Proofs.ProcessTransportRecvSafeClock
import Harness.Proofs.ProcessTransportRecvUpdate
import Harness.Proofs.ProcessTransportTraceSender
import Harness.Proofs.ProcessTransportPollTraceCalls
import Harness.Proofs.ProcessTransportPollTraceTail
import Harness.Proofs.Transport.ReceiveRoutineProtected
import Harness.Proofs.Transport.ReceiveRoutineEntry
import Harness.Proofs.Transport.ReceiveRoutineDispatch
import Harness.Proofs.Transport.ReceiveRoutineSample
import Harness.Proofs.HighMainBootProtectReturn
import Harness.Proofs.ProcessServiceCallsAdvance
import Harness.Proofs.ProcessScrubQuiet
import Harness.Proofs.ProcessScrubHelper

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open _root_.Harness.Proofs.ProcessScrub (HelperStep HelperCut certQuiet)
open _root_.Harness.Spec.Headline (bioArguments mbedCode)
open _root_.Harness.Spec.ServiceSecurity (slotCpu)
open _root_.Harness.Spec.ServiceSlot (SecureForeign)
open Kernel.Spec.PacketFilter (FilterConfig)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3
attribute [local irreducible] _root_.Harness.Spec.Runtime.Run.state

namespace Receive
open Recv
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {s t u root : Slot.CPU} {n i : Nat} {dst : Word} {vs : List Word}
    {z : Socket} {p : Peer} {cfg : FilterConfig}

private inductive Delivery : Slot.CPU → Slot.CPU → Prop
  | nil (s : Slot.CPU) : Delivery s s
  | cons {s u t : Slot.CPU} (step : CertStep s u) (keep : Code.PreservesPrivate s u)
      (target : ProtectedTarget u) (tail : Delivery u t) : Delivery s t

private theorem Delivery.join (a : Delivery s t) (b : Delivery t u) : Delivery s u := by
  induction a with
  | nil => exact b
  | cons step keep target _ ih => exact .cons step keep target (ih b)

private theorem Delivery.walk (a : Delivery s t) : CertWalk s t := by
  induction a with
  | nil => exact .nil _
  | cons step _ _ _ ih => exact .cons step ih

private theorem cleanPath (w : CleanProtectedWalk s t) : Delivery s t := by
  induction w with
  | nil => exact .nil _
  | cons step keep target _ ih => exact .cons (CleanProtectedWalk.step step) keep.keep target ih

private theorem Delivery.replay {r : KernelRun} {k a cut : Nat}
    (w : Delivery s t) (run : ServiceTrace.Run r k cut)
    (away : s.RIP ≠ pcAt _root_.Harness.Spec.Headline.ServiceSite.post) (ka : k ≤ a) (ac : a ≤ cut)
    (b : Boundary r a s) :
    ServiceTrace.Through (HelperStep r k cut) (HelperCut r) a cut fun l => Boundary r l t := by
  induction w generalizing a with
  | nil => exact .inr ⟨a,Nat.le_refl _,ac,.empty,b⟩
  | @cons s u t step keep target _ ih =>
    rcases ServiceTrace.advanceThrough run.horizon run.view run.forms step.service ka ac b with
      ⟨retry,last⟩ | ⟨j,aj,_,retry,jc,before,after⟩
    · exact .inl ⟨fun l al lt => _root_.Harness.Proofs.ProcessScrub.HelperStep.retry (retry l al lt) step,
        _root_.Harness.Proofs.ProcessScrub.HelperCut.ofStep certQuiet step away last⟩
    · refine (ih (a := j+1) target.2.1 (by omega) jc after).prepend (by omega) ?_
      intro l al lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with early | rfl
      · exact _root_.Harness.Proofs.ProcessScrub.HelperStep.retry (retry l al early) step
      · exact ordinary before after keep target run.horizon jc step

private def Payload (dst : Word) (n : Nat) : Prop :=
  ∀ {a b : Slot.CPU} {lo hi : Nat}, Binary.Change a b lo hi →
    dst.toNat ≤ lo → hi ≤ dst.toNat + n → Code.PreservesPrivate a b

section
attribute [local instance] SiteScope.noFill

private theorem copyAux (fuel : Nat) (a : RingAt s dst n i) (left : i + fuel = n)
    (keep : Payload dst n) :
    ∃ t, Recv.Copied s t dst n ∧ Delivery s t := by
  induction fuel generalizing s i with
  | zero => have := a.more; omega
  | succ fuel ih =>
    obtain ⟨b,pb,kb⟩ := safeRingLoad a.here a.base a.reads
    have first : Binary.Change s b dst.toNat (dst.toNat+n) := .still pb.mem
    obtain ⟨c,pc,⟨w,cert⟩⟩ := ringStore pb.toAt (a.room.move first) a.low
      ((kb 2 (by decide)).trans a.index) ((kb 14 (by decide)).trans a.output) a.more
    obtain ⟨d,pd,gd⟩ := safeRingContinue pc
    have bound := a.room.address a.more
    have more := a.more
    have write := keep w.change (by omega) (by omega)
    have path : Delivery s d :=
      (cleanPath pb.safe).join (.cons cert write (protectedAddress pc.ip) (cleanPath pd.safe))
    have delta : Binary.Change s d dst.toNat (dst.toNat+n) :=
      (first.then (w.change.expand (by omega) (by omega))).then (.still pd.mem)
    have kept : Keep s d [2,7] := by
      intro j free
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
      rw [gd,w.regs,setReg,ite_eq_right free.1]
      exact kb j (by simpa using free.2)
    have add : gpr c 2 + 1 = BitVec.ofNat 64 (i+1) := by
      rw [w.regs,kb 2 (by decide),a.index,BitVec.ofNat_add]
      rfl
    have count : gpr c 3 = BitVec.ofNat 64 n := by rw [w.regs,kb 3 (by decide),a.count]
    by_cases last : n = i + 1
    · have done : gpr c 3 = gpr c 2 + 1 := by rw [count,add,last]
      rw [ite_eq_left done] at pd
      exact ⟨d,⟨path.walk,pd.toAt,delta,kept⟩,path⟩
    · have next : gpr c 3 ≠ gpr c 2 + 1 := by
        rw [count,add]
        intro eq
        have same := congrArg BitVec.toNat eq
        have small := a.size
        rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
          Nat.mod_eq_of_lt (by omega)] at same
        exact last same
      rw [ite_eq_right next] at pd
      have b : RingAt d dst n (i+1) := ⟨pd.toAt,a.room.move delta,a.low,by rw [gd]; exact add,
        (kept 3 (by decide)).trans a.count,(kept 6 (by decide)).trans a.base,
        (kept 14 (by decide)).trans a.output,fun j => delta.read (a.reads j),by omega,a.size⟩
      obtain ⟨t,tail,walk⟩ := ih b (by omega)
      have full := path.join walk
      exact ⟨t,⟨full.walk,tail.here,delta.then tail.changed,
        fun j ok => (tail.kept j ok).trans (kept j ok)⟩,full⟩

private theorem toDrainPrivate (p : At s 0xe56) (pos : gpr s 0 ≠ 0)
    (room : WritableRange s (gpr s 14) (gpr s 15).toNat)
    (low : Launch.Machine.textEnd ≤ (gpr s 14).toNat)
    (readable : RingReads s) (head : DataReadable s 0x10002f2b0 8)
    (keep : Payload (gpr s 14) (min (gpr s 0).toNat (gpr s 15).toNat)) :
    ∃ t, ToDrain s t ∧ Delivery s t := by
  let n := min (gpr s 0).toNat (gpr s 15).toNat
  obtain ⟨a,pa,ka,count⟩ := safeSelectCount p
  obtain ⟨b,pb,gb⟩ := safeLoadHead pa.toAt (head.of_external_eq pa.mem)
  have cap : gpr a 15 = gpr s 15 := ka _ (by decide)
  have len : (gpr b 3).toNat = n := by rw [gb]; exact count
  have hd : gpr b 1 = memLoad s.external 0x10002f2b0 64 := by rw [gb,pa.mem]; rfl
  have kb : Keep s b [1,2,3,6,7] := by
    intro j free
    have ks : ∀ j : Reg, j ∉ ([1,2,3,6,7] : List Reg) → j ≠ 1 ∧ j ∉ ([3] : List Reg) :=
      by decide
    obtain ⟨ne,k⟩ := ks j free
    rw [gb,setReg,ite_eq_right ne,ka j k]
  rw [cap] at pb
  by_cases zero : gpr s 15 = 0
  · rw [ite_eq_left zero] at pb
    have path : Delivery s b := cleanPath (pa.join pb).safe
    exact ⟨b,⟨path.walk,pb.toAt,.still (pb.mem.trans pa.mem),len,hd,kb⟩,path⟩
  rw [ite_eq_right zero] at pb
  obtain ⟨c,pc,gc⟩ := safeStartCopy pb.toAt
  have pre := pa.join (pb.join pc)
  have delta : Binary.Change s c (gpr s 14).toNat ((gpr s 14).toNat+n) := .still pre.mem
  have small := (gpr s 0).isLt
  have v0 : 0 < (gpr s 0).toNat := by
    apply Nat.pos_of_ne_zero
    intro eq
    apply pos
    rw [← BitVec.toNat_inj]
    exact eq
  have v15 : 0 < (gpr s 15).toNat := by
    apply Nat.pos_of_ne_zero
    intro eq
    apply zero
    rw [← BitVec.toNat_inj]
    exact eq
  have sub : n ≤ (gpr s 15).toNat := Nat.min_le_right _ _
  have slice : WritableRange s (gpr s 14) n :=
    ⟨room.start,Nat.le_trans (Nat.add_le_add_left sub _) room.bound,
      fun j hj => room.bytes _ (Nat.lt_of_lt_of_le hj sub)⟩
  have atC : RingAt c (gpr s 14) n 0 := by
    refine ⟨pc.toAt,slice.move delta,low,by rw [gc]; rfl,?_,by rw [gc]; rfl,?_,
      fun j => delta.read (readable j),by unfold n; omega,
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) small⟩
    · rw [gc,← len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
      rfl
    · rw [gc]
      exact kb 14 (by decide)
  obtain ⟨t,body,walk⟩ := copyAux n atC (by omega) keep
  have path := (cleanPath pre.safe).join walk
  refine ⟨t,⟨path.walk,body.here,delta.then body.changed,?_,?_,?_⟩,path⟩
  · rw [body.kept 3 (by decide),gc]
    exact len
  · rw [body.kept 1 (by decide),gc]
    exact hd
  intro j free
  have subset : ∀ j : Reg, j ∉ ([1,2,3,6,7] : List Reg) →
      j ∉ ([2,7] : List Reg) ∧ j ≠ 2 ∧ j ≠ 6 := by decide
  obtain ⟨k,ne2,ne6⟩ := subset j free
  rw [body.kept j k,gc,setReg,ite_eq_right ne6,setReg,ite_eq_right ne2,kb j free]

private theorem deliverPrivate (frame : Fr s 0xe56 n vs) (reach : Reach cfg z)
    (network : NetworkAt s cfg z p)
    (len : gpr s 0 = memLoad s.external Global.rcv_len 64)
    (pos : gpr s 0 ≠ 0)
    (buf : WritableRange s (gpr s 14) (gpr s 15).toNat)
    (low : 0x100060130 ≤ (gpr s 14).toNat) (away : Apart s vs)
    (safe : Payload (gpr s 14) (min (gpr s 0).toNat (gpr s 15).toNat)) :
    ∃ t q, Delivered s t n vs cfg z q ∧
      Delivery s t := by
  have here : Http.Cpu.At s 0xe56 := ⟨frame.mapped,frame.ready,frame.wide,frame.rip⟩
  obtain ⟨a,copy,first⟩ := toDrainPrivate here pos buf (Nat.le_trans (by decide) low)
    (ringReads network.access) (network.access.read (by decide)) safe
  have fa := copy.frame frame away
  have na := network.above reach copy.changed low
  have same := SameTransport.above copy.changed (Nat.le_trans (by decide) low)
  have length : gpr a 0 = memLoad a.external Global.rcv_len 64 := by
    rw [copy.kept 0 (by decide),len,same.load Global.rcv_len 64 (by decide)]
  have used : (gpr a 3).toNat ≤ (gpr a 0).toNat := by
    rw [copy.count,copy.kept 0 (by decide)]
    exact Nat.min_le_left _ _
  obtain ⟨b,d,second⟩ := safeDrain copy.point (na.access.write (by decide)) (na.access.write (by decide))
  have fb := d.frame fa
  obtain ⟨q,nb⟩ := d.network na reach length used
  obtain ⟨t,branch,k⟩ := safeWindowChecks d.point
  have sp : stackPtr t = stackPtr b := k 4 (by decide)
  have all : stackPtr t = stackPtr s := sp.trans
    ((d.kept 4 (by decide)).trans (copy.kept 4 (by decide)))
  have r13 := (k 13 (by decide)).trans ((d.kept 13 (by decide)).trans (copy.kept 13 (by decide)))
  have count : (gpr t 3).toNat = min (gpr s 0).toNat (gpr s 15).toNat := by
    rw [k 3 (by decide),d.kept 3 (by decide),copy.count]
  have completed {j : Nat} (endPath : DepthPath 0 b t j) :
      Delivery s t :=
    first.join ((cleanPath second.safe).join (cleanPath endPath.safe))
  rcases branch with path | path
  · have full := completed path
    exact ⟨t,q,⟨full.walk,⟨a,b,copy,d,path.mem⟩,all,r13,count,
      nb.same reach path.mem,
      .inl ⟨path.mapped,fb.wide,path.ready,path.ip,fb.bank.same sp path.mem⟩⟩,full⟩
  · have full := completed path
    exact ⟨t,q,⟨full.walk,⟨a,b,copy,d,path.mem⟩,all,r13,count,
      nb.same reach path.mem,
      .inr ⟨path.mapped,fb.wide,path.ready,path.ip,fb.bank.same sp path.mem⟩⟩,full⟩

private theorem loopStep (h : Loop root s 0xe06 vs) (reach : Reach cfg z)
    (net : NetworkAt s cfg z p)
    (privateWrites : ∀ {a b : Slot.CPU}, Output root a b → Code.PreservesPrivate a b) :
    ∃ t q, Delivery s t ∧ NetworkAt t cfg z q ∧
      memLoad t.external Global.state 32 = memLoad s.external Global.state 32 ∧
      Output root s t ∧ (Tail root t 0xeda 36 vs ∨ Tail root t 0xec2 36 vs ∨
        (Loop root t 0xe2c vs ∧ memLoad t.external Global.state 32 ≠ 4 ∧ t.external = s.external)) := by
  obtain ⟨a,w,mem,keep,choice⟩ := safeClassify h.frame net.access
  have na := net.same reach mem
  have state : memLoad a.external Global.state 32 = memLoad s.external Global.state 32 := by rw [mem]
  rcases choice with ⟨f,len,pos⟩ | ⟨f,_,live⟩ | ⟨f,_⟩
  · have data := h.readOnly f mem keep
    obtain ⟨t,q,d,walk⟩ := deliverPrivate f reach na len pos data.buf data.low data.away
      (by
        intro x y lo hi d base bound
        apply privateWrites
        apply Recv.Writes.buffer d
        · rw [← data.pointer]
          exact base
        · rw [← data.pointer,← data.capacity]
          omega)
    have dep : (stackPtr t).toNat + 40 = (stackPtr root).toNat := by
      rw [d.sp,data.depth]
    have r := d.preserved.trans data.r13
    obtain ⟨x,y,copy,drained,unchanged⟩ := d.effects
    have buffer : Output root a x :=
      Writes.buffer copy.changed (by rw [data.pointer]; exact Nat.le_refl _) (by rw [data.pointer,data.capacity]; omega)
    have writes : Output root s t :=
      (Writes.same mem).join (buffer.join
        ((Writes.network drained.changed (by decide)).join (.same unchanged)))
    refine ⟨t,q,(cleanPath w.safe).join walk,d.network,(d.state data.low).trans state,writes,?_⟩
    rcases d.branch with ret | ack
    · exact .inl ⟨ret,dep,r⟩
    · exact .inr (.inl ⟨ack,dep,r⟩)
  · exact ⟨a,p,cleanPath w.safe,na,state,.same mem,.inr (.inr ⟨h.readOnly f mem keep,live,mem⟩)⟩
  · exact ⟨a,p,cleanPath w.safe,na,state,.same mem,.inl (h.readOnly f mem keep).tail⟩

end

end Receive

namespace Receive
open Recv
variable {r : KernelRun} {k i t depth : Nat} {cfg : FilterConfig}
    {s u root : Slot.CPU} {z z' : Socket} {p : Peer} {vs : List Word}

private structure Children (r : KernelRun) (k t : Nat) (root : Slot.CPU) : Prop where
  run : ServiceTrace.Run r k t
  poll : TracePollOnlineAbove
  send : TraceSendSegment
  space : Launch.Machine.srcEnd + 328 ≤ (stackPtr root).toNat
  privateWrites : ∀ {a b : Slot.CPU}, Output root a b → Code.PreservesPrivate a b

private def ReceiveResult (r : KernelRun) (k i t : Nat) (cfg : FilterConfig)
    (z : Socket) (root s : Slot.CPU) (vs : List Word) : Prop :=
  ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
    ∃ u z', Boundary r l u ∧ Reach cfg z' ∧ Returned root u vs cfg z z' ∧
      (Dead s → Dead u) ∧ Output root s u

private theorem ReceiveResult.before (h : ReceiveResult r k i t cfg z' root u vs)
    (same : Poll.Preserved z z') (dead : Dead s → Dead u) (writes : Output root s u) :
    ReceiveResult r k i t cfg z root s vs := by
  rcases h with stop | ⟨l,il,lt,part,w,y,post,reach,ret,hdead,full⟩
  · exact .inl stop
  · exact .inr ⟨l,il,lt,part,w,y,post,reach,⟨ret.frame,ret.sp,ret.saved,
      same.trans ret.same,ret.online,ret.access⟩,fun d => hdead (dead d),writes.join full⟩

private theorem complete (h : Tail root s 0xeda depth (pcAt 0x16e4 :: vs))
    (calls : Children r k t root) (ki : k ≤ i) (it : i ≤ t) (atExit : Boundary r i s)
    (reach : Reach cfg z) (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    ReceiveResult r k i t cfg z root s vs := by
  obtain ⟨u,path,f,sp,mem,_,saved⟩ := h.safeReturned
  refine ServiceTrace.Through.bind
    (helperThrough calls.run (CleanProtectedWalk.forget path.safe)
      (by rw [h.frame.rip]; decide) ki it atExit) ?_
  intro m _ mt _ post
  exact .inr ⟨m,Nat.le_refl _,mt,.empty,u,z,post,reach,
    ⟨f,sp,saved,.refl _,online,⟨p,net.same reach mem⟩⟩,
    fun d => by unfold Dead; rw [mem]; exact d,Writes.same mem⟩

private theorem advertise (h : Tail root s 0xec2 36 (pcAt 0x16e4 :: vs))
    (calls : Children r k t root) (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (reach : Reach cfg z) (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    ReceiveResult r k i t cfg z root s vs := by
  have run := calls.run
  have dep := h.depth
  have high := calls.space
  obtain ⟨a,w,call,args,stamp,na,_,state⟩ := h.safeUpdate reach online net (by omega)
  have size := call.depth
  refine ServiceTrace.Through.bind (helperThrough run (CleanProtectedWalk.forget w.safe)
    (by rw [h.frame.rip]; decide) ki it before) ?_
  intro j ij jt _ atSend
  refine ServiceTrace.Through.bind
    (calls.send (d := 16) run (Nat.le_trans ki ij) jt atSend reach call.frame na.access na.route
      stamp args (Segment.update online p.rcvNxt p.window)
      (by decide) (by decide) (by decide) (by omega)) ?_
  rintro l jl lt _ ⟨_,u,ok,atRet,reach',result,_,_⟩
  have ret := Updated.ofSend result reach na online
  obtain ⟨same,on⟩ := ret.socket online
  obtain ⟨q,nu⟩ := ret.access
  obtain ⟨v,path,mem,tail,_⟩ := h.safeUpdated call ret.frame ret.sp ret.saved
  refine ServiceTrace.Through.bind (helperThrough run (CleanProtectedWalk.forget path.safe)
    (by rw [ret.frame.rip]; decide) (by omega) lt atRet) ?_
  intro m lm mt _ atExit
  have dead : Dead s → Dead v := by
    unfold Dead
    intro d
    rw [mem]
    exact ret.dead (state.trans d)
  have w₁ : Output root s a := Writes.stack call.delta (by omega) (by omega)
  have w₂ : Output root a u :=
    Writes.callee ret.writes.change ret.writes.gap ret.writes.guard (by omega) (by omega)
  exact (complete tail calls (by omega) mt atExit reach' on (nu.same reach' mem)).before
    same dead (w₁.join (w₂.join (.same mem)))

private def ResumeLoop (r : KernelRun) (k i t : Nat) (cfg : FilterConfig) (root : Slot.CPU)
    (vs : List Word) : Prop :=
  ∀ {m : Nat} {u : Slot.CPU} {z : Socket} {q : Peer}, i < m → m ≤ t →
    Boundary r m u → Reach cfg z → z.phase = .online → NetworkAt u cfg z q →
    Loop root u 0xe06 (pcAt 0x16e4 :: vs) → ReceiveResult r k m t cfg z root u vs

private theorem widenClock {a b c : Slot.CPU} {ra : Nat}
    (call : CertClockCall (zone := SiteScope.noFill) a b c ra) : CertClockCall a b c ra := by
  obtain ⟨request,steps⟩ := call
  exact ⟨request,CleanProtectedWalk.forgetWalk steps⟩

private theorem again (h : Loop root s 0xe39 (pcAt 0x16e4 :: vs))
    (calls : Children r k t root) (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (reach : Reach cfg z) (online : z.phase = .online) (net : NetworkAt s cfg z p)
    (next : ResumeLoop r k i t cfg root vs) : ReceiveResult r k i t cfg z root s vs := by
  have run := calls.run
  have depth := h.depth
  have high : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat := by
    have := calls.space
    omega
  obtain ⟨a,x,call,w⟩ := safeRepeatedSample (n := 30) h.frame high
  refine ServiceTrace.Through.bind (helperThrough run (CleanProtectedWalk.forget w.safe)
    (by rw [h.frame.rip]; decide) ki it before) ?_
  intro j ij jt _ atClock
  refine ServiceTrace.Through.bind (helperClock run (widenClock call) high (Nat.le_trans ki ij) jt atClock) ?_
  rintro l _ lt _ ⟨jl,b,value,back,edge,reply⟩
  obtain ⟨u,path,nu,state,_,writes,branch⟩ :=
    h.safeTick (env := physicalEnv r k t) reach net call edge reply
  refine ServiceTrace.Through.bind (helperThrough run (CleanProtectedWalk.forget path.safe)
    (by rw [reply.ip]; decide) (by omega) lt back) ?_
  intro m lm mt _ last
  have dead : Dead s → Dead u := fun d => state.trans d
  rcases branch with ⟨restart,_⟩ | ⟨stop,_⟩
  · exact (next (by omega) mt last reach online nu restart).before (.refl _) dead writes
  · exact (complete stop.tail calls (by omega) mt last reach online nu).before (.refl _) dead writes

private theorem waitRead (h : Loop root s 0xe2c (pcAt 0x16e4 :: vs))
    (calls : Children r k t root) (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (reach : Reach cfg z) (online : z.phase = .online) (net : NetworkAt s cfg z p)
    (live : ¬ Dead s) (next : ResumeLoop r k i t cfg root vs) :
    ReceiveResult r k i t cfg z root s vs := by
  have run := calls.run
  have dep := h.depth
  have room := calls.space
  obtain ⟨a,w,call,na⟩ := h.safePoll reach net (by omega)
  have size := call.depth
  have high : Launch.Machine.srcEnd + 280 ≤ (stackPtr a).toNat := by omega
  refine ServiceTrace.Through.bind (helperThrough run (CleanProtectedWalk.forget w.safe)
    (by rw [h.frame.rip]; decide) ki it before) ?_
  intro j ij jt _ atPoll
  refine ServiceTrace.Through.bind
    (calls.poll (d := 0) run (Nat.le_trans ki ij) jt atPoll reach call.frame na.access na.route
      na.sock na.peer online (by decide) (by decide) (by decide) high) ?_
  rintro l jl lt _ ⟨_,b,y,back,reach',ret,_,_⟩
  obtain ⟨q,peer⟩ := ret.peer
  have nb : NetworkAt b cfg y q := ⟨ret.socket,peer,ret.route,ret.access⟩
  obtain ⟨pos,_,_⟩ := h.polled call ret.frame ret.sp ret.saved ret.writes.change
  obtain ⟨u,path,mem,_,branch⟩ := pos.safePolledBranch
  refine ServiceTrace.Through.bind (helperThrough run (CleanProtectedWalk.forget path.safe)
    (by rw [ret.frame.rip]; decide) (by omega) lt back) ?_
  intro m lm mt _ last
  have nu := nb.same reach' mem
  have dead : Dead s → Dead u := fun d => False.elim (live d)
  have w₁ : Output root s a := Writes.stack call.delta (by omega) (by omega)
  have w₂ : Output root a b :=
    Writes.callee ret.writes.change ret.writes.gap ret.writes.guard (by omega) (by omega)
  have writes := w₁.join (w₂.join (Writes.same mem))
  rcases branch with stop | sample
  · exact (complete stop.tail calls (by omega) mt last reach' ret.online nu).before
      ret.same dead writes
  · have later : ResumeLoop r k m t cfg root vs := by
      intro l' u' z' p' ml
      exact next (by omega)
    exact (again sample calls (by omega) mt last reach' ret.online nu later).before
      ret.same dead writes

private theorem runLoop (h : Loop root s 0xe06 (pcAt 0x16e4 :: vs))
    (calls : Children r k t root) (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (reach : Reach cfg z) (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    ReceiveResult r k i t cfg z root s vs := by
  suffices go : ∀ fuel j, t < j + fuel → k ≤ j → j ≤ t →
      ∀ {u : Slot.CPU} {y : Socket} {q : Peer}, Boundary r j u → Reach cfg y →
      y.phase = .online → NetworkAt u cfg y q → Loop root u 0xe06 (pcAt 0x16e4 :: vs) →
      ReceiveResult r k j t cfg y root u vs from
    go (t+1) i (by omega) ki it before reach online net h
  intro fuel
  induction fuel with
  | zero =>
    intro j bound _ jt
    omega
  | succ fuel ih =>
    intro j bound kj jt u y q here live on nu head
    obtain ⟨v,peer,w,nv,state,writes,branch⟩ := loopStep head live nu calls.privateWrites
    refine ServiceTrace.Through.bind
      (w.replay calls.run (by rw [head.frame.rip]; decide) kj jt here) ?_
    intro m jm mt _ last
    have dead : Dead u → Dead v := fun d => state.trans d
    rcases branch with stop | update | ⟨poll,openSocket,_⟩
    · exact (complete stop calls (Nat.le_trans kj jm) mt last live on nv).before
        (.refl _) dead writes
    · exact (advertise update calls (Nat.le_trans kj jm) mt last live on nv).before
        (.refl _) dead writes
    · have next : ResumeLoop r k m t cfg root vs := by
        intro l x z' p' ml lt
        exact ih l (by omega) (by omega) lt
      exact (waitRead poll calls (Nat.le_trans kj jm) mt last live on nv
        openSocket next).before (.refl _) dead writes

private theorem transport (h : Recv.Input s (pcAt 0x16e4 :: vs))
    (calls : Children r k t s) (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i s)
    (reach : Reach cfg z) (online : z.phase = .online) (net : NetworkAt s cfg z p) :
    ReceiveResult r k i t cfg z s s vs := by
  have run := calls.run
  obtain ⟨w,a,x,head,call,path,_⟩ := h.safeFirst calls.space
  have depth := head.depth
  have high : Launch.Machine.srcEnd + 48 ≤ (stackPtr w).toNat := by
    have := calls.space
    omega
  refine ServiceTrace.Through.bind
    (helperThrough run (CleanProtectedWalk.forget path.safe)
      (by rw [h.frame.rip]; decide) ki it before) ?_
  intro j ij jt _ atClock
  refine ServiceTrace.Through.bind
    (helperClock run (widenClock call) high (Nat.le_trans ki ij) jt atClock) ?_
  rintro l jl lt _ ⟨_,b,value,back,edge,reply⟩
  obtain ⟨u,after,init,d,loop,nu⟩ :=
    h.safeLoop (env := physicalEnv r k t) head call edge reply reach net
  refine ServiceTrace.Through.bind
    (helperThrough run (CleanProtectedWalk.forget after.safe)
      (by rw [reply.ip]; decide) (by omega) lt back) ?_
  intro m lm mt _ last
  have same := SameTransport.above d (by decide)
  have w₁ : Output s s w := Writes.stack head.saves (by omega) (Nat.le_refl _)
  have w₂ : Output s w u := Writes.stack init.delta (by omega) (by omega)
  exact (runLoop loop calls (by omega) mt last reach online nu).before (.refl _)
    (fun old => (same.load Global.state 32 (by decide)).trans old) (w₁.join w₂)

open RecvBlock

private theorem receiveBlock {entry : Slot.CPU} (run : ServiceTrace.Run r k t)
    (ki : k ≤ i) (it : i ≤ t) (before : Boundary r i root)
    (reach : Reach cfg z) (online : z.phase = .online) (net : Recv.NetworkAt root cfg z p)
    (args : bioArguments entry root) (here : Http.Cpu.At root 0x1685)
    (room : Launch.Machine.srcEnd + 360 ≤ (stackPtr root).toNat) :
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) i t fun l =>
      i < l ∧ ∃ u z', Boundary r l u ∧ Reach cfg z' ∧ RecvBlock.Completed root u cfg z z' := by
  have keep : ∀ {a b : Slot.CPU}, Recv.CallbackOutput root a b → Code.PreservesPrivate a b := by
    obtain ⟨_,_,_,_,_,_,whereAt,_⟩ := args (.inr here.ip)
    change (0x100060130 ≤ (gpr root 6).toNat ∧
      (gpr root 6).toNat + (gpr root 2).toNat ≤ 0x100160678) ∨
      ((stackPtr root).toNat + 8 ≤ (gpr root 6).toNat ∧
      (gpr root 6).toNat + (gpr root 2).toNat ≤ (stackPtr entry).toNat) at whereAt
    intro a b writes x secret
    change (0x100de79a4 ≤ x.toNat ∧ x.toNat < 0x100de7db0) ∨
      (0x103ef0000 ≤ x.toNat ∧ x.toNat < 0x103ef1000) at secret
    have high : 0x103ef1000 + 360 ≤ (stackPtr root).toNat := room
    exact writes.other x (by unfold Recv.Modified; omega)
  obtain ⟨frame,code⟩ := callbackFrame (n := 45) args (.inr rfl) here
    (backed before run ki it) (by decide)
  obtain ⟨limit,safe,_⟩ := libraryReturn code
  obtain ⟨s,x,h,saves,entrySteps,push,edge,_⟩ := Routine.toClock frame
  have high : Launch.Machine.srcEnd + 48 ≤ (stackPtr s).toNat := by
    have := h.dist
    omega
  obtain ⟨a,call,request⟩ := HighMain.BootTime.callProtected (n := 36) h.point push edge high
  have savedTarget : ProtectedTarget s := Routine.protectedAddress (by rw [h.point.rip]; decide)
  have path := (entrySteps.toProtected room savedTarget).join request
  refine ServiceTrace.Through.bind
    (helperThrough run path (by rw [here.ip]; decide) ki it before) ?_
  intro j ij jt _ atClock
  refine ServiceTrace.Through.bind (helperClock run call high (Nat.le_trans ki ij) jt atClock) ?_
  rintro l _ lt _ ⟨jl,b,value,resumed,edgeClock,reply⟩
  obtain ⟨y,back,rest⟩ := HighMain.BootTime.backProtected
    (env := physicalEnv r k t) call h.point edgeClock reply
  obtain ⟨u,steps,delta,branch⟩ :=
    Routine.afterSample Routine.fromClock h saves back net.access limit safe
  have dest : ProtectedTarget u := by
    rcases branch with done | ⟨v,invoke⟩
    · exact Routine.protectedReturn (by rw [done.rip]; exact code)
    · exact Routine.protectedAddress (by rw [invoke.point.rip]; decide)
  have resumedPath := rest.join (steps.toProtected room dest)
  refine ServiceTrace.Through.bind
    (helperThrough run resumedPath (by rw [reply.ip]; decide)
      (by omega) lt resumed) ?_
  intro m lm mt _ atBranch
  have floorU : floor ≤ (stackPtr root).toNat - 72 := by
    have := h.dist
    have := call.room
    omega
  have nu := net.above reach delta (Nat.le_trans (by decide) floorU)
  have same := SameTransport.above delta (Nat.le_trans (by decide) floorU)
  have dead : Dead root → Dead u :=
    fun old => (same.load Global.state 32 (by decide)).trans old
  have spill : Recv.CallbackOutput root root u :=
    Recv.Writes.stack delta (by omega) (Nat.le_refl _)
  rcases branch with done | ⟨v,invoke⟩
  · exact .inr ⟨m,Nat.le_refl _,mt,.empty,by omega,u,z,atBranch,reach,
      done.ready,done.rip,done.stack,done.kept,.refl _,online,⟨p,nu⟩,dead,spill⟩
  have input := invoke.input args here.ip delta
  have space : Launch.Machine.srcEnd + 328 ≤ (stackPtr u).toNat := by
    have := invoke.depth
    omega
  have tx : TraceSendSegment := traceSendSegment ServiceTrace.advanceThrough certQuiet
  have poll : TracePollOnlineAbove :=
    tracePollOnlineAbove ServiceTrace.advanceThrough certQuiet tx Poll.traceTailCallAbove
  have children : Children r k t u :=
    ⟨run,poll,tx,space,
      fun {_ _} w => keep (Recv.Writes.callback w invoke.depth invoke.dst invoke.cap)⟩
  refine ServiceTrace.Through.bind
    (transport input children (by omega) mt atBranch reach online nu) ?_
  rintro n mn nt _ ⟨w,z',atRet,reach',ret,dead',writes⟩
  obtain ⟨f,last,result⟩ :=
    Routine.fromReceive invoke limit safe ret.frame ret.sp ret.saved
  have returnTarget : ProtectedTarget f :=
    Routine.protectedReturn (by rw [result.rip]; exact code)
  refine ServiceTrace.Through.bind
    (helperThrough run (last.toProtected room returnTarget)
      (by rw [ret.frame.rip]; decide) (by omega) nt atRet) ?_
  intro o no ot _ final
  obtain ⟨q,ny⟩ := ret.access
  have further : Recv.CallbackOutput root u w :=
    Recv.Writes.callback writes invoke.depth invoke.dst invoke.cap
  refine .inr ⟨o,Nat.le_refl _,ot,.empty,by omega,f,z',final,reach',
    result.ready,result.rip,result.stack,result.kept,ret.same,ret.online,
    ⟨q,ny.same reach' result.mem⟩,?_,spill.join (further.join (.same result.mem))⟩
  intro old
  unfold Dead
  rw [result.mem]
  exact dead' (dead old)

end Receive

theorem traceReceive {r : KernelRun} {k t i j : Nat} {f : SecureForeign} {u : Slot.CPU}
    {cfg : FilterConfig} {z : Socket} {p : Peer}
    (run : ServiceTrace.Run r k t) (ki : k ≤ j) (jt : j ≤ t)
    (dest : Boundary r j u) (reach : Reach cfg z) (online : z.phase = .online)
    (net : Recv.NetworkAt u cfg z p)
    (args : bioArguments (slotCpu r (i+1)) (slotCpu r j)) (site : Http.Cpu.At u 0x1685) :
    ServiceTrace.Through (HelperStep r k t) (HelperCut r) j t fun m =>
      ∃ y q v, Boundary r m v ∧ Reach cfg y ∧ y.phase = .online ∧
        Recv.NetworkAt v cfg y q ∧ y.prior = z.prior ∧
        LibraryChanges f u v (stackPtr (slotCpu r (i+1))).toNat ∧ mbedCode v.RIP := by
  obtain ⟨plain,room⟩ := bioArgs dest args (.inr site.ip)
  change Launch.Machine.srcEnd + 376 ≤ (stackPtr u).toNat at room
  have high : Launch.Machine.srcEnd + 360 ≤ (stackPtr u).toNat := by omega
  rcases Receive.receiveBlock run ki jt dest reach online net plain site high with
    cut | ⟨m,lo,hi,path,_,v,y,last,live,done⟩
  · exact .inl cut
  obtain ⟨q,access⟩ := done.access
  refine .inr ⟨m,lo,hi,path,y,q,v,last,live,done.online,access,done.same.prior,
    LibraryChanges.ofReceive done.writes high plain site,?_⟩
  rw [done.rip]
  exact (plain (.inr site.ip)).2.2.1

end JobChannel.HTTPS.Agent.ServiceElf.Transport.SegmentTLS
