import Kernel.Proofs.HighCopyIngressNetRxField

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

structure RxLoadTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x y : PlatformState) (o : StepObs) : Prop where
  passive : RxPassive w e sig b k x y o
  track : RxTrack w e sig k x y o
  other : x.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc
  site : HighCert.KernelPauseStep w e sig k x y o ∨
    ∃ pc op, NetRun.Sampled w e sig pc op k x y o

theorem RxLoadTick.stable (s : RxLoadTick w e sig b k x y o) :
    Frame (Resume.StableByte w) x.cpu.external y.cpu.external := by
  rcases s.site with irq | ⟨_,_,read⟩
  · exact irq.slot.stable
  · exact read.frame

theorem RxLoadTick.inputs (s : RxLoadTick w e sig b k x y o) (hw : valid w) :
    Frame Direct.Inputs x.cpu.external y.cpu.external :=
  s.stable.mono fun _ hp => Direct.Inputs.stable hw hp

theorem rxSampleTyped (b : PlatformState) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e x) (state : KernelState x)
    (site : HighCert.Site (fun _ => True) pc op)
    (ip : x.cpu.RIP = pc) (other : pc ≠ FsRun.lm.rxCopyEntryPc)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (mx : ∀ t, (op.book t).MXCSR = t.MXCSR)
    (guard : ∀ {a}, HighCert.Ready w e a → Matches (view x) (view a) → op.guard (view a))
    (none : ∀ a q, (op.eval a q).write = .none)
    (parts : ∀ {t a c obs}, NetRun.Sampled w e sig pc op t a c obs → Segments a →
      Matches (view x) (view a) → SecureParts w e sig b t a c obs) :
    Resume.PlanCost e sig (RxLoadTick w e sig b) 1 i x (RxSampled w e sig pc op i x) := by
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
    have chk := rxSample s (parts s sa.segments mt) ctrl other
    obtain ⟨post,kc,dc,_,_,carry⟩ := s.after
    obtain ⟨_,issue,svc⟩ := s.bus
    have kern := (sa.raise (sig k)).fixed (issue.fixed svc)
    exact ⟨c,o,s.edge,⟨chk,.sample s skip mx,fun eq => other (ipa.symm.trans eq),
      .inr ⟨_,_,s⟩⟩,⟨post,kern,ka.trans kc,da.trans dc,fr.trans s.frame,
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
    have away : a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := fun eq => other (ipa.symm.trans eq)
    have ipc : Registry.PC.skip d := by
      unfold Registry.PC.skip
      rw [p.trip.delivery.rip]
      decide
    exact ⟨_,c,p.trip.detour
      ⟨rxPause pre.world enter ⟨fun _ => text,pre.masked⟩ away,
        .pause pre.world p.trip.enter enter (fun eq => skip (ipa.symm.trans eq)),away,.inl enter⟩
      ⟨rxPause pre.world leave (NanoTime.Sys.pauseLeaveControl p) no,
        .pause pre.world p.trip.leave leave ipc,no,.inl leave⟩,
      ⟨path.trans (HighCert.kernelDetour p pre sa.segments).span,post,p.kernel sa,
        ka.trans keep,da.trans p.data,mt.trans res.direct,fr.trans p.trip.restore.frame⟩,
      p.consumes⟩

theorem rxPollTyped {h : Nat} (b : PlatformState) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e x) (state : KernelState x) (ip : x.cpu.RIP = 0x20970f)
    (reg : (view x).regs[1] = NetRun.Rx.index h) :
    Resume.PlanCost e sig (RxLoadTick w e sig b) 1 i x (RxPolled w e sig h i x) := by
  refine rxSampleTyped b handler ready state (NetRun.Rx.pollSiteAt h _ fun _ _ => trivial)
    ip (by decide) (by decide) (fun _ => rfl) ?_ (fun _ _ => rfl) ?_
  · intro a ha mt
    exact NetRun.Rx.pollGuard ha (h := h) (by rw [mt.regs,reg])
  · intro t a c obs s seg mt
    exact pollParts s seg (h := h) (by rw [mt.regs,reg])

theorem rxCqTyped {code : List UInt8} {len bits off h : Nat} {dst : BitVec 5} {am : AddrMode}
    (b : PlatformState) (handler : KernelHandler w e sig)
    (ready : HighCert.Ready w e x) (state : KernelState x)
    (ip : x.cpu.RIP = pc) (other : pc ≠ FsRun.lm.rxCopyEntryPc)
    (skip : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (load : NicAdmin.LoadSite pc (Direct.NicAdmin.load code len bits dst am))
    (ok : CqField off bits) (addr : (view x).ea am len = cqAddr h off)
    (verified : HighCert.Verified (cqFetch h off code len bits dst am)) :
    Resume.PlanCost e sig (RxLoadTick w e sig b) 1 i x
      (RxSampled w e sig pc (cqFetch h off code len bits dst am) i x) := by
  refine rxSampleTyped b handler ready state (cqSite _ load verified fun _ _ => trivial)
    ip other skip (fun _ => rfl) ?_ (fun _ _ => rfl) ?_
  · intro a ha mt
    exact cqGuard ok ha ((NetRun.Rx.sameAddress mt am len).trans addr)
  · intro t a c obs s seg _
    exact cqParts ok load verified s seg

end Kernel.Proofs.Direct.SlotModel.NetRow
