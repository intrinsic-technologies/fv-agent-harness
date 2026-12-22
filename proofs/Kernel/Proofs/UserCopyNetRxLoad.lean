import Kernel.Proofs.HighCopyIngressNetRxFetch
import Kernel.Proofs.UserCopyNetCost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i k : Nat} {o : StepObs} {pc : Addr} {op : Form}

theorem rxSampleTypedCopy (b : PlatformState) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e x) (state : KernelState x)
    (site : HighCert.Site (fun _ => True) pc op)
    (ip : x.cpu.RIP = pc) (other : CopyGuard.Away pc)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (mx : ∀ t, (op.book t).MXCSR = t.MXCSR)
    (guard : ∀ {a}, HighCert.Ready w e a → Matches (view x) (view a) → op.guard (view a))
    (none : ∀ a q, (op.eval a q).write = .none)
    (parts : ∀ {t a c obs}, NetRun.Sampled w e sig pc op t a c obs → Segments a →
      Matches (view x) (view a) → SecureParts w e sig b t a c obs) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (RxLoadTick w e sig b)) 1 i x (RxSampled w e sig pc op i x) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Span e sig (HighCert.KernelPauseStep w e sig) i x k a ∧
      HighCert.Ready w e a ∧ KernelState a ∧ Kept x a ∧ DataKept x a ∧
      Matches (view x) (view a) ∧ Frame (Resume.StableByte w) x.cpu.external a.cpu.external)
    ⟨.zero _ _,ready,state,.refl _,.refl _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨path,pre,sa,ka,da,mt,fr⟩ blocked
    have raised := pre.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have ipa : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨c,o,s⟩ := NetRun.sample site pre clear ipa (guard pre mt) (none _)
    have ctrl : RunControl a := ⟨fun _ => ipa.symm ▸ site.bytes.1,pre.masked⟩
    have chk := rxSample s (parts s sa.segments mt) ctrl other.1
    obtain ⟨post,kc,dc,_,_,carry⟩ := s.after
    obtain ⟨_,issue,svc⟩ := s.bus
    have kern := (sa.raise (sig k)).fixed (issue.fixed svc)
    exact ⟨c,o,s.edge,⟨⟨chk,.sample s skip mx,fun eq => other.1 (ipa.symm.trans eq),
      .inr ⟨_,_,s⟩⟩,ipa.symm ▸ other.2.1,(show CopyGuard.Away a.cpu.RIP from ipa.symm ▸ other).site⟩,
      ⟨post,kern,ka.trans kc,da.trans dc,fr.trans s.frame,
      k,a,o,rfl,path,mt,s,chk.guarded⟩,carry⟩
  · rintro k a _ _ ⟨path,pre,sa,ka,da,mt,fr⟩ go
    have ipa : a.cpu.RIP = pc := mt.pc.trans ip
    have text : inText a.cpu.RIP := ipa.symm ▸ site.bytes.1
    obtain ⟨d,c,o,r,p⟩ := handler pre.toReady sa.segments text go
    obtain ⟨post,keep,res⟩ := (HighCert.phase p).resume pre sa.segments
    have enter : HighCert.KernelPauseStep w e sig k a d o :=
      ⟨.enter pre sa.segments (HighCert.phase p),.enter p⟩
    have leave : HighCert.KernelPauseStep w e sig (k+1) d c r :=
      ⟨.leave pre sa.segments (HighCert.phase p),.leave p⟩
    have no : d.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by rw [p.trip.delivery.rip]; decide
    have away : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := fun eq => other.1 (ipa.symm.trans eq)
    have ipc : Registry.PC.skip d := by
      unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    have enterAway : CopyGuard.Away a.cpu.RIP := ipa.symm ▸ other
    have leaveAway : CopyGuard.Away d.cpu.RIP := by
      rw [p.trip.delivery.rip]
      unfold CopyGuard.Away
      decide
    exact ⟨_,c,p.trip.detour
      ⟨⟨rxPause pre.world enter ⟨fun _ => text,pre.masked⟩ away,
        .pause pre.world p.trip.enter enter (fun eq => skip (ipa.symm.trans eq)),away,.inl enter⟩,
        enterAway.2.1,enterAway.site⟩
      ⟨⟨rxPause pre.world leave (NanoTime.Sys.pauseLeaveControl p) no,
        .pause pre.world p.trip.leave leave ipc,no,.inl leave⟩,
        leaveAway.2.1,leaveAway.site⟩,
      ⟨path.trans (HighCert.kernelDetour p pre sa.segments).span,post,p.kernel sa,
        ka.trans keep,da.trans p.data,mt.trans res.direct,fr.trans p.trip.restore.frame⟩,
      p.consumes⟩

theorem rxPollTypedCopy {h : Nat} (b : PlatformState) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e x) (state : KernelState x) (ip : x.cpu.RIP = 0x20970f)
    (reg : (view x).regs[1] = NetRun.Rx.index h) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (RxLoadTick w e sig b)) 1 i x (RxPolled w e sig h i x) := by
  refine rxSampleTypedCopy b handler ready state (NetRun.Rx.pollSiteAt h _ fun _ _ => trivial)
    ip (by unfold CopyGuard.Away; decide) (by decide) (fun _ => rfl) ?_ (fun _ _ => rfl) ?_
  · intro a ha mt
    exact NetRun.Rx.pollGuard ha (h := h) (by rw [mt.regs,reg])
  · intro t a c obs s seg mt
    exact pollParts s seg (h := h) (by rw [mt.regs,reg])

theorem rxCqTypedCopy {code : List UInt8} {len bits off h : Nat} {dst : BitVec 5} {am : AddrMode}
    (b : PlatformState) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e x) (state : KernelState x)
    (ip : x.cpu.RIP = pc) (other : CopyGuard.Away pc)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (load : NicAdmin.LoadSite pc (Direct.NicAdmin.load code len bits dst am))
    (ok : CqField off bits) (addr : (view x).ea am len = cqAddr h off)
    (verified : HighCert.Verified (cqFetch h off code len bits dst am)) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (RxLoadTick w e sig b)) 1 i x
      (RxSampled w e sig pc (cqFetch h off code len bits dst am) i x) := by
  refine rxSampleTypedCopy b handler ready state (cqSite _ load verified fun _ _ => trivial)
    ip other skip (fun _ => rfl) ?_ (fun _ _ => rfl) ?_
  · intro a ha mt
    exact cqGuard ok ha ((NetRun.Rx.sameAddress mt am len).trans addr)
  · intro t a c obs s seg _
    exact cqParts ok load verified s seg

end Kernel.Proofs.Direct.SlotModel.NetRow

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunService (Reading Running Held Descriptor Packet Ends)
open Kernel.Proofs.Direct.SlotModel.NetRun.Rx (Fetched indexed index widen atZero)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {boot x y : PlatformState} {i j h : Nat} {live : List RxCompletion} {c : RxCompletion}
  {pc : Addr} {regs : Runtime.Array 32 Addr}

theorem rxReadFieldCopy {code : List UInt8} {len bits off : Nat}
    {dst : BitVec 5} {am : AddrMode} {Q : Addr → Prop}
    (site : NicAdmin.LoadSite pc (Direct.NicAdmin.load code len bits dst am))
    (handler : KernelHandler w e sig) (ready : HighCert.Ready w e x)
    (state : KernelState x) (inv : Reading e sig boot h c live i x)
    (ip : x.cpu.RIP = pc) (addr : (view x).ea am len = cqAddr h off)
    (bound : CqField off bits) (other : CopyGuard.Away pc)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (verified : HighCert.Verified (cqFetch h off code len bits dst am))
    (use : ∀ {m P}, Descriptor m h c → Packet P m c →
      Q ((memLoad m (cqAddr h off) bits).setWidth 64)) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (RxLoadTick w e sig boot)) 1 i x (fun j y =>
      ∃ v, Q v ∧ RxFetched w e sig boot h c live x (pc + bump len) ((view x).put dst v) j y) := by
  have plan := rxCqTypedCopy (i := i) boot handler ready state ip other skip site bound addr verified
  refine plan.weaken ?_
  intro j y r
  obtain ⟨k,a,_,rfl,paused,mt,s,cpu⟩ := r.last
  obtain ⟨before,frames⟩ := inv.through
    (paused.map fun _ _ _ _ _ irq => .interrupt irq.slot.interruption irq.slot.replays)
  obtain ⟨post,held⟩ := before.edge s.edge (cpu.cpu.preserves cpu.empty cpu.register)
  obtain ⟨more,run⟩ := before
  have current : Running e sig boot k h (c :: (live ++ more)) a := run
  obtain ⟨desc,pkt⟩ := current.ring.current
  have pcEq : y.cpu.RIP = pc + bump len :=
    Eq.trans s.result.pc (congrArg (fun p : Addr => p + bump len) s.ip)
  have regsEq : (view y).regs = (view a).put dst
      ((memLoad a.cpu.external (cqAddr h off) bits).setWidth 64) := s.result.regs
  rw [View.put,mt.regs] at regsEq
  exact ⟨_,use desc pkt,⟨r.ready,r.kernel.segments,r.kept,r.frame,post,
    (frames c List.mem_cons_self).trans (held c List.mem_cons_self),
    pcEq,regsEq,Eq.trans s.result.flags mt.flags⟩,r.kernel,r.data⟩

theorem rxReadIdCopy (handler : KernelHandler w e sig) (ready : HighCert.Ready w e x)
    (state : KernelState x) (inv : Reading e sig boot h c live i x)
    (ip : x.cpu.RIP = 0x209744) (ptr : (view x).regs[13] = 0x1605000)
    (idx : (view x).regs[1] = index h) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (RxLoadTick w e sig boot)) 1 i x
      (RxFetched w e sig boot h c live x 0x20974a (Vector.set (view x).regs 14 (bump c.id))) := by
  have ok : HighCert.Verified (IngressFilter.read16X (cqAddr h 6) 0x45 6 (.sib 13 (some 1) 0 (.d8 6))) :=
    IngressFilter.read16X_ok (cqAddr h 6) 0x45 6 (.sib 13 (some 1) 0 (.d8 6))
      (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl
  refine (rxReadFieldCopy (Q := fun v => v = bump c.id) (off := 6) NetRun.ip209744
    handler ready state inv ip (indexed (r := 1) _ ptr idx rfl) (by unfold CqField; decide)
    (by unfold CopyGuard.Away; decide) (by decide) ok ?_).weaken ?_
  · intro m P desc pkt
    exact widen (desc.operands pkt.small pkt.fits).1
  · rintro _ _ ⟨_,rfl,result⟩
    exact result

theorem rxReadLengthCopy (handler : KernelHandler w e sig) (ready : HighCert.Ready w e x)
    (state : KernelState x) (inv : Reading e sig boot h c live i x)
    (ip : x.cpu.RIP = 0x20974a) (ptr : (view x).regs[13] = 0x1605000)
    (idx : (view x).regs[1] = index h) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (RxLoadTick w e sig boot)) 1 i x
      (RxFetched w e sig boot h c live x 0x209750 (Vector.set (view x).regs 3 (bump c.len))) := by
  have ok : HighCert.Verified (IngressFilter.read16X (cqAddr h 4) 0x41 3 (.sib 13 (some 1) 0 (.d8 4))) :=
    IngressFilter.read16X_ok (cqAddr h 4) 0x41 3 (.sib 13 (some 1) 0 (.d8 4))
      (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl
  refine (rxReadFieldCopy (Q := fun v => v = bump c.len) (off := 4) NetRun.ip20974a
    handler ready state inv ip (indexed (r := 1) _ ptr idx rfl) (by unfold CqField; decide)
    (by unfold CopyGuard.Away; decide) (by decide) ok ?_).weaken ?_
  · intro m P desc pkt
    exact widen (desc.operands pkt.small pkt.fits).2.1
  · rintro _ _ ⟨_,rfl,result⟩
    exact result

theorem rxReadOffsetCopy (handler : KernelHandler w e sig) (ready : HighCert.Ready w e x)
    (state : KernelState x) (inv : Reading e sig boot h c live i x)
    (ip : x.cpu.RIP = 0x209750) (ptr : (view x).regs[13] = 0x1605000)
    (idx : (view x).regs[1] = index h) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (RxLoadTick w e sig boot)) 1 i x
      (RxFetched w e sig boot h c live x 0x209756
        (Vector.set (view x).regs 1 (bump c.metadata.offset.toNat))) := by
  have ok : HighCert.Verified (IngressFilter.read8X (cqAddr h 14) 0x41 1 (.sib 13 (some 1) 0 (.d8 14))) :=
    IngressFilter.read8X_ok (cqAddr h 14) 0x41 1 (.sib 13 (some 1) 0 (.d8 14))
      (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl
  refine (rxReadFieldCopy (Q := fun v => v = bump c.metadata.offset.toNat) (off := 14)
    NetRun.ip209750 handler ready state inv ip (indexed (r := 1) _ ptr idx rfl)
    (by unfold CqField; decide) (by unfold CopyGuard.Away; decide) (by decide) ok ?_).weaken ?_
  · intro m P desc pkt
    exact widen (desc.operands pkt.small pkt.fits).2.2.1
  · rintro _ _ ⟨_,rfl,result⟩
    exact result

theorem rxFieldsCopy (handler : KernelHandler w e sig) (ready : HighCert.Ready w e x)
    (state : KernelState x) (inv : Reading e sig boot h c live i x)
    (ip : x.cpu.RIP = 0x209744) (ptr : (view x).regs[13] = 0x1605000)
    (idx : (view x).regs[1] = index h) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (RxLoadTick w e sig boot)) 3 i x
      (RxFetched w e sig boot h c live x 0x209756
        (Vector.set (Vector.set (Vector.set (view x).regs 14 (bump c.id)) 3 (bump c.len))
          1 (bump c.metadata.offset.toNat))) := by
  refine (rxReadIdCopy handler ready state inv ip ptr idx).bind (m := 2) ?_
  intro k a req
  have ptr' : (view a).regs[13] = 0x1605000 := by simp [req.regsEq,ptr]
  have idx' : (view a).regs[1] = index h := by simp [req.regsEq,idx]
  refine (rxReadLengthCopy handler req.ready req.kernel req.reading req.ip ptr' idx').bind (m := 1) ?_
  intro l b len
  have ptr'' : (view b).regs[13] = 0x1605000 := by simp [len.regsEq,ptr']
  have idx'' : (view b).regs[1] = index h := by simp [len.regsEq,idx']
  refine (rxReadOffsetCopy handler len.ready len.kernel len.reading len.ip ptr'' idx'').weaken ?_
  intro j y off
  exact ⟨⟨off.ready,off.segments,(req.kept.trans len.kept).trans off.kept,
    (req.frame.trans len.frame).trans off.frame,off.reading,(req.held.trans len.held).trans off.held,
    off.ip,by rw [off.regsEq,len.regsEq,req.regsEq],(off.flags.trans len.flags).trans req.flags⟩,
    off.kernel,(req.data.trans len.data).trans off.data⟩

theorem rxReadEndsCopy (handler : KernelHandler w e sig) (ready : HighCert.Ready w e x)
    (state : KernelState x) (inv : Reading e sig boot h c live i x)
    (ip : x.cpu.RIP = 0x209789) (ptr : (view x).regs[13] = 0x1605000)
    (idx : (view x).regs[0] = index h) :
    Resume.PlanCost e sig (CopyGuard.WithSite e sig 0 (RxLoadTick w e sig boot)) 1 i x (fun j y =>
      ∃ v : Addr, ((~~~(v.setWidth 32)) &&& 0x0c000000 = 0 ↔ Ends c) ∧
        RxFetched w e sig boot h c live x 0x20978e (Vector.set (view x).regs 0 v) j y) := by
  have ok : HighCert.Verified (IngressFilter.read32X (cqAddr h 0) 0x41 0 (.sib 13 (some 0) 0 (.d8 0))) :=
    IngressFilter.read32X_ok (cqAddr h 0) 0x41 0 (.sib 13 (some 0) 0 (.d8 0))
      (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl
  refine rxReadFieldCopy (Q := fun v => (~~~(v.setWidth 32)) &&& 0x0c000000 = 0 ↔ Ends c)
    (off := 0) NetRun.ip209789 handler ready state inv ip
    (indexed (r := 0) _ ptr idx rfl) (by unfold CqField; decide) (by unfold CopyGuard.Away; decide) (by decide) ok ?_
  intro m P desc pkt
  have low (word : BitVec 32) : (word.setWidth 64).setWidth 32 = word := by bv_kernel
  rw [cqAddr,atZero,low]
  exact (desc.operands pkt.small pkt.fits).2.2.2

end Kernel.Proofs.Direct.SlotModel.NetRow
