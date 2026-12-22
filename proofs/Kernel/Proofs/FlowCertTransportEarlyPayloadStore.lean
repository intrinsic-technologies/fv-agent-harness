import Kernel.Proofs.FlowCertTransportEarlyGroupRead

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena NicBar
open EntryRestore.Nic.Link (Tail «masked» bit slot Output accepted)
open NicExec (Guarded)
open EntryRestore.Handoff (quietES)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {v : View} {store join test more stop : Addr} {op : UInt8} {δ : BitVec 8}

theorem payloadMaskKept (sites : Tail store join test more stop op δ) (pc : v.pc = store) :
    Guard 1 v (LoaderBoundary.KeepsDirection v (Output (store+3) («masked» v.regs) v.ram)) := by
  apply Local.Kernel.Proofs.Direct.NicBar.payloadAt pc
  exact .issue (Local.Kernel.Proofs.Direct.NicBar.payloadSite sites.mask (by decide) (by decide)) rfl trivial
    (fun _ => .nil) fun _ => .done ⟨⟨rfl,rfl,rfl⟩,dfBit_store _ v.flags⟩

theorem payloadSaveKept (sites : Tail store join test more stop op δ)
    (bp : x.cpu.GPR[5] = 0x123ffd0)
    (out : Output (store+3) («masked» x.cpu.GPR) x.cpu.external v) :
    Guard 1 v (LoaderBoundary.KeepsDirection v (Output join («masked» x.cpu.GPR)
      (memStore x.cpu.external 0x123ffa4 (bit x.cpu.GPR)))) := by
  obtain ⟨ip,regs,ram⟩ := out
  have ea : slot v.regs = 0x123ffa4 := by
    have keep : v.regs[5] = x.cpu.GPR[5] := by simp [regs,«masked»]
    rw [slot,keep,bp]
    decide
  refine .issue (Local.Kernel.Proofs.Direct.NicBar.payloadSite sites.save (by decide) (by decide)) ip ?_ (fun _ => ?_)
    fun _ => .done ⟨⟨?_,regs,?_⟩,rfl⟩
  · change Inside Workspace (slot v.regs) 4
    rw [ea]
    direct_guard []
  · change Journal (Write.store (slot v.regs) (v.regs[2].setWidth 32)).journal
    rw [ea]
    exact Journal.store (by decide) (by decide) (by unfold BudgetSep; decide)
  · change v.pc + 3 = join
    rw [ip,sites.next]
  · change memStore v.ram (slot v.regs) (v.regs[2].setWidth 32) = _
    have low : v.regs[2].setWidth 32 = bit x.cpu.GPR := by
      rw [regs,«masked»,Vector.getElem_set_self]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      omega
    rw [ram,ea,low]

variable [Kernel.Proofs.NetworkConfig]

theorem payloadCaptureKept (he : EnvValid c6iMetalLayout e)
    (pre : Span e sig (Kept (Guarded w e sig)) i x k z) (lt : i < k)
    (h : Live.Ready w e z) (out : Output (store+3) («masked» x.cpu.GPR) x.cpu.external v)
    (df : dfBit v.flags = dfBit x.cpu.RFLAGS)
    (mt : Matches v (view z)) (fr : Frame (Resume.StableByte w) v.ram z.cpu.external)
    (cert : Guard 1 v (LoaderBoundary.KeepsDirection v (Output join («masked» x.cpu.GPR)
      (memStore x.cpu.external 0x123ffa4 (bit x.cpu.GPR))))) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 1 k z
      (fun j y => StringStep x y ∧ PayloadStore w e sig store join i x j y) := by
  cases cert with
  | @issue _ _ _ pc f site ip guard safe cont =>
    refine Live.single (G := Resume.Eligible sig)
      (I := fun _ a => Live.Ready w e a ∧ Matches v (view a) ∧
        Frame (Resume.StableByte w) v.ram a.cpu.external) ⟨h,mt,fr⟩ ?_ ?_
    · rintro t a le path ⟨ha,ma,stable⟩ blocked
      have raised := ha.raise (sig t)
      have clear : ¬ Resume.Pending (raiseSignal (sig t) a) :=
        fun pending => blocked ⟨pending,raised.cpu.free,raised.cpu.run.movss⟩
      obtain ⟨c,o,step,post,carry⟩ :=
        Live.measure ha site.original (ma.pc.trans ip) (site.original.stable ma guard).1 clear
      have next := step.resultFrom site.original ma guard
      have frame := NicExec.stableResult site.original step ma guard stable
      cases cont (reading e sig f t a) with
      | done result =>
        obtain ⟨⟨rip,regs,ram⟩,last⟩ := result
        have history := ((pre.trans path).snoc step.edge
          (issueKept site step ma guard safe))
        have same := history.fold (fun _ b => b.cpu.ES = x.cpu.ES) rfl
          (fun _ _ _ _ prev _ hit => (quietES hit.logged.1.1).trans prev)
        rw [ram] at frame
        exact ⟨c,o,step.edge,issueKept site step ma guard safe,
          ⟨⟨same,(congrArg dfBit next.flags).trans (last.trans df)⟩,
            post,next.pc.trans rip,next.regs.trans regs,frame,t,a,o,Nat.lt_of_lt_of_le lt le,rfl,
            (pre.trans path).map (fun _ _ _ _ _ chk => chk.logged.1),step.edge,ha.cpu.core.priv,
            ma.pc.trans out.1,ma.regs.trans out.2.1⟩,carry⟩
    · rintro t a _ _ ⟨ha,ma,stable⟩ go
      have atPc : a.cpu.RIP = pc := ma.pc.trans ip
      obtain ⟨r,c,o,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
        (atPc.symm ▸ site.original.bytes.1) ha.precise ha.dma ha.bar go
      exact ⟨_,c,Kept.detour ha trip
        ⟨fun eq => site.skip (atPc.symm.trans eq), fun eq => site.rx (atPc.symm.trans eq)⟩
        ⟨.enter ha trip,.enter trip.trip.delivery⟩ ⟨.leave trip,.leave trip.trip.restore⟩,
        ⟨ha.resume trip,ma.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,
        trip.consumes⟩

theorem payloadStoreKept (sites : Tail store join test more stop op δ)
    (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e x)
    (ip : x.cpu.RIP = store) (bp : x.cpu.GPR[5] = 0x123ffd0) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 2 i x
      (fun j y => StringStep x y ∧ PayloadStore w e sig store join i x j y) := by
  apply (followGuard (i := i) (sig := sig) he h (payloadMaskKept sites ip)).history.bind (m := 1)
  rintro k z ⟨path,lt,hz,v,⟨out,df⟩,mt,fr⟩
  exact payloadCaptureKept he path lt hz out df mt fr (payloadSaveKept sites bp out)

end Kernel.Proofs.Direct.NetRun.Early
