import Kernel.Proofs.IngressRunMaskActual

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PacketFilter
open Kernel.Proofs.Direct.IngressFilter (readOnly CheckedCall callPCs callCost callSize
  ScheduledExit packetPolicy)
open Kernel.Proofs.Direct.IngressFilter.Timed (Cursor Booked Stamp)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b start a c d : PlatformState} {j h i : Nat} {o r : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}
  {pc : Addr} {ps : List Addr}

structure RxFilterIssue (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pkt : RxCompletion) (pc : Addr) (i : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  ip : a.cpu.RIP = pc
  site : ∃ v op, HighCert.Witness (RxPost.Buffer pkt.id) readOnly w e sig i a c o v pc op ∧
    Stamp pc op ∧ ∀ q, (op.eval v q).write = .none
  booked : Booked pc (raiseSignal (sig i) a) c
  bus : ∃ t, BusStep e (raiseSignal (sig i) a) t ∧ RunIngress.FilterStep (raiseSignal (sig i) a) t

inductive RxFilterPrefix (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (start : PlatformState)
    (h : Nat) (pkt : RxCompletion) (live : List RxCompletion) (f : ByteArray) :
    List Addr → Nat → PlatformState → Prop where
  | initial :
      RunService.Reading e sig b h pkt live j start →
      RunService.Payload start.cpu.external pkt.id pkt.metadata.offset.toNat f →
      f.size = pkt.len →
      RxFilterPrefix w e sig b j start h pkt live f (callPCs f.size) j start
  | issue {i : Nat} {a c : PlatformState} {o : StepObs} {pc : Addr} {ps : List Addr} :
      RxFilterPrefix w e sig b j start h pkt live f (pc :: ps) i a →
      Direct.IngressFilter.Timed.Cursor (effectiveCfg pin w.deviceMac) f w e sig b start h pkt live
        (pc :: ps) i a →
      ¬ Resume.Pending (raiseSignal (sig i) a) →
      RxFilterIssue w e sig pkt pc i a c o → CheckedCall pkt w e sig i a c o →
      RxFilterPrefix w e sig b j start h pkt live f ps (i+1) c
  | pause {i : Nat} {a d c : PlatformState} {o r : StepObs} {pc : Addr} {ps : List Addr} :
      RxFilterPrefix w e sig b j start h pkt live f (pc :: ps) i a →
      Direct.IngressFilter.Timed.Cursor (effectiveCfg pin w.deviceMac) f w e sig b start h pkt live
        (pc :: ps) i a →
      KernelPause w e sig i a d c o r →
      CheckedCall pkt w e sig i a d o → CheckedCall pkt w e sig (i+1) d c r →
      RxFilterPrefix w e sig b j start h pkt live f (pc :: ps) (i+2) c

theorem RxFilterPrefix.interval (path : RxFilterPrefix w e sig b j start h pkt live f ps i a) :
    RunService.Reading e sig b h pkt live j start ∧
    RunService.Payload start.cpu.external pkt.id pkt.metadata.offset.toNat f ∧
    f.size = pkt.len ∧ j ≤ i ∧ Span e sig (CheckedCall pkt w e sig) j start i a := by
  induction path with
  | initial inv pay size => exact ⟨inv,pay,size,Nat.le_refl _,.zero _ _⟩
  | issue _ _ _ _ chk ih =>
    obtain ⟨inv,pay,size,le,span⟩ := ih
    exact ⟨inv,pay,size,Nat.le_succ_of_le le,.snoc span chk.kernel.edge chk⟩
  | pause _ _ _ enter leave ih =>
    obtain ⟨inv,pay,size,le,span⟩ := ih
    exact ⟨inv,pay,size,by omega,
      .snoc (.snoc span enter.kernel.edge enter) leave.kernel.edge leave⟩

structure RxFilterCursor (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (start : PlatformState)
    (h : Nat) (pkt : RxCompletion) (live : List RxCompletion) (f : ByteArray)
    (ps : List Addr) (i : Nat) (a : PlatformState) : Prop where
  entry : RunIngress.FilterEntry w e sig b j start
  suffix : ∃ pre, callPCs f.size = pre ++ ps
  run : Direct.IngressFilter.Timed.Cursor (effectiveCfg pin w.deviceMac) f w e sig b start h pkt live ps i a
  prior : RxFilterPrefix w e sig b j start h pkt live f ps i a

inductive RxFilterTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (start : PlatformState)
    (h : Nat) (pkt : RxCompletion) (live : List RxCompletion) (f : ByteArray) : Check where
  | issue {i : Nat} {a c : PlatformState} {o : StepObs} {pc : Addr} {ps : List Addr} :
      RxFilterCursor w e sig b j start h pkt live f (pc :: ps) i a →
      RxFilterIssue w e sig pkt pc i a c o → CheckedCall pkt w e sig i a c o →
      RxFilterTick w e sig b j start h pkt live f i a c o
  | enter {i : Nat} {a d c : PlatformState} {o r : StepObs} {pc : Addr} {ps : List Addr} :
      RxFilterCursor w e sig b j start h pkt live f (pc :: ps) i a →
      KernelPause w e sig i a d c o r → CheckedCall pkt w e sig i a d o →
      RxFilterTick w e sig b j start h pkt live f i a d o
  | leave {i : Nat} {a d c : PlatformState} {o r : StepObs} {pc : Addr} {ps : List Addr} :
      RxFilterCursor w e sig b j start h pkt live f (pc :: ps) i a →
      KernelPause w e sig i a d c o r → CheckedCall pkt w e sig (i+1) d c r →
      RxFilterTick w e sig b j start h pkt live f (i+1) d c r

theorem RxFilterTick.checked (tick : RxFilterTick w e sig b j start h pkt live f i a c o) :
    CheckedCall pkt w e sig i a c o := by
  cases tick <;> assumption

theorem RxFilterTick.entry (tick : RxFilterTick w e sig b j start h pkt live f i a c o) :
    RunIngress.FilterEntry w e sig b j start := by
  cases tick with
  | issue s _ _ | enter s _ _ | leave s _ _ => exact s.entry

theorem RxFilterTick.interval (tick : RxFilterTick w e sig b j start h pkt live f i a c o) :
    RunService.Reading e sig b h pkt live j start ∧
    RunService.Payload start.cpu.external pkt.id pkt.metadata.offset.toNat f ∧
    f.size = pkt.len ∧ j ≤ i ∧ Span e sig (CheckedCall pkt w e sig) j start i a := by
  cases tick with
  | issue cur _ _ | enter cur _ _ => exact cur.prior.interval
  | leave cur p _ =>
    obtain ⟨inv,pay,size,le,span⟩ := cur.prior.interval
    obtain ⟨enter,_,_⟩ := cur.run.resume p
    exact ⟨inv,pay,size,Nat.le_succ_of_le le,.snoc span enter.kernel.edge enter⟩

def RxFilterNext (before after : List Addr) : Prop := ∃ pc, before = pc :: after

theorem rxFilterNormal :
    Resume.Normal e sig (RxFilterTick w e sig b j start h pkt live f) (Resume.Eligible sig)
      (RxFilterCursor w e sig b j start h pkt live f) RxFilterNext (fun ps => ps = []) := by
  rintro (_ | ⟨pc,ps⟩) i a cur more blocked
  · exact (more rfl).elim
  have run := cur.run
  have raised := run.ready.raise (sig i)
  have clear : ¬ Resume.Pending (raiseSignal (sig i) a) :=
    fun p => blocked ⟨p,raised.free,raised.run.movss⟩
  obtain ⟨v,code,ram,mt,fr⟩ := run.suffix
  obtain ⟨op,origin,stamp,pub,ip,g,nw,cont⟩ := code.uncons w
  obtain ⟨c,o,wit,ready,_,keep,carry⟩ :=
    HighCert.ordinary run.ready run.state.segments clear origin ip mt g
  obtain ⟨⟨inv,held⟩,rel,frame⟩ := wit.result (packetPolicy (boot := b) (rank := h)
    (pkt := pkt) (live := live) (m := start.cpu.external)) ⟨run.inv,run.held⟩ fr
  obtain ⟨t,issued,_⟩ := wit.bus
  have checked : CheckedCall pkt w e sig i a c o :=
    .issue wit (fun _ _ bad => False.elim bad) pub
  have issuedAt : RxFilterIssue w e sig pkt pc i a c o :=
    ⟨mt.pc.trans ip,⟨v,op,wit,stamp,nw⟩,stamp.witness wit,t,issued.uniform.1,
      .read issued.raw raised.core.priv (nw _)⟩
  obtain ⟨pre,eq⟩ := cur.suffix
  refine ⟨ps,c,o,⟨pc,rfl⟩,checked.kernel.edge,.issue cur issuedAt checked,
    ⟨cur.entry,⟨pre ++ [pc],?_⟩,⟨ready,wit.kernel run.state,run.kept.trans keep,
      run.data.trans wit.data,inv,held,_,cont (reading e sig op i a),?_,rel,frame⟩,
      .issue cur.prior run clear issuedAt checked⟩,carry⟩
  · rw [eq,List.append_assoc]
    rfl
  · simp only [Effect.apply,nw,Write.ram]
    exact ram

theorem rxFilterPauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (RxFilterTick w e sig b j start h pkt live f) (Resume.Eligible sig)
      (RxFilterCursor w e sig b j start h pkt live f) (fun ps => ps = []) := by
  rintro (_ | ⟨pc,ps⟩) i a cur more go
  · exact (more rfl).elim
  have run := cur.run
  obtain ⟨d,c,o,r,p⟩ := handler run.ready.toReady run.state.segments run.erase.current.2 go
  obtain ⟨first,second,next⟩ := run.resume p
  exact ⟨_,c,p.trip.detour (.enter cur p first) (.leave cur p second),
    ⟨cur.entry,cur.suffix,next,.pause cur.prior run p first second⟩,p.consumes⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
