import Kernel.Proofs.NicBarEventConsume
import Kernel.Proofs.EntryRestoreStringFlow

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open scoped X86.Machine.Hardware
open EntryRestore.Nic.Link (Tail «masked» bit slot Output)
open NicExec (Guarded SafeJournal)
open EntryRestore.Handoff (StringStep quietES)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x z : PlatformState} {i k : Nat} {v : View}
  {store join test more stop : Addr} {op : UInt8} {d : BitVec 8}

theorem payloadSite {pc : Addr} {f : Form} (site : Site pc f)
    (len : 0 < f.bytes.length) (first : f.bytes[0]? ≠ some 0x55) :
    PC.Site Site pc f := by
  refine ⟨site,?_⟩
  rintro rfl
  have byte := congrArg (fun bs : List UInt8 => bs[0]?) site.bytes.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using len :
    0 < (List.range f.bytes.length).length),List.getElem_range,Option.map_some] at byte
  exact first (byte.symm.trans (by decide +kernel))

theorem payloadAt {n : Nat} {pc : Addr} {Q : View → Prop} (eq : v.pc = pc)
    (run : PC.Guard n ⟨pc,v.regs,v.flags,v.ram⟩ Q) : PC.Guard n v Q := by
  rw [← eq] at run
  exact run

private theorem maskGuard (sites : Tail store join test more stop op d) (pc : v.pc = store) :
    PC.Guard 1 v (LoaderBoundary.KeepsDirection v (Output (store+3) («masked» v.regs) v.ram)) := by
  apply payloadAt pc
  exact .issue (payloadSite sites.mask (by decide) (by decide)) rfl trivial
    (fun _ => .nil) fun _ => .done ⟨⟨rfl,rfl,rfl⟩,dfBit_store _ v.flags⟩

private theorem saveGuard (sites : Tail store join test more stop op d)
    (bp : x.cpu.GPR[5] = 0x123ffd0)
    (out : Output (store+3) («masked» x.cpu.GPR) x.cpu.external v) :
    PC.Guard 1 v (LoaderBoundary.KeepsDirection v (Output join («masked» x.cpu.GPR)
      (memStore x.cpu.external 0x123ffa4 (bit x.cpu.GPR)))) := by
  obtain ⟨ip,regs,ram⟩ := out
  have ea : slot v.regs = 0x123ffa4 := by
    have keep : v.regs[5] = x.cpu.GPR[5] := by simp [regs,«masked»]
    rw [slot,keep,bp]
    decide
  refine .issue (payloadSite sites.save (by decide) (by decide)) ip ?_ (fun _ => ?_)
    fun _ => .done ⟨⟨?_,regs,?_⟩,rfl⟩
  · change Inside Workspace (slot v.regs) 4
    rw [ea]
    direct_guard []
  · change SafeJournal (Write.store (slot v.regs) (v.regs[2].setWidth 32)).journal
    rw [ea]
    exact SafeJournal.store (by decide) (by decide)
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

private theorem captureSave (he : EnvValid c6iMetalLayout e)
    (pre : Span e sig (PC.protect (Guarded w e sig)) i x k z) (lt : i < k)
    (h : Live.Ready w e z) (out : Output (store+3) («masked» x.cpu.GPR) x.cpu.external v)
    (df : dfBit v.flags = dfBit x.cpu.RFLAGS)
    (mt : Matches v (view z)) (fr : Frame (Resume.StableByte w) v.ram z.cpu.external)
    (cert : PC.Guard 1 v (LoaderBoundary.KeepsDirection v (Output join («masked» x.cpu.GPR)
      (memStore x.cpu.external 0x123ffa4 (bit x.cpu.GPR))))) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 1 k z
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
          ⟨NicExec.guardedIssue site.original step ma guard safe,
            fun eq => site.skip ((ma.pc.trans ip).symm.trans eq)⟩)
        have same := history.fold (fun _ b => b.cpu.ES = x.cpu.ES) rfl
          (fun _ _ _ _ prev _ hit => (quietES hit.1.1).trans prev)
        rw [ram] at frame
        exact ⟨c,o,step.edge,⟨NicExec.guardedIssue site.original step ma guard safe,
          fun eq => site.skip ((ma.pc.trans ip).symm.trans eq)⟩,
          ⟨⟨same,(congrArg dfBit next.flags).trans (last.trans df)⟩,
            post,next.pc.trans rip,next.regs.trans regs,frame,t,a,o,Nat.lt_of_lt_of_le lt le,rfl,
            (pre.trans path).map (fun _ _ _ _ _ chk => chk.1),step.edge,ha.cpu.core.priv,
            ma.pc.trans out.1,ma.regs.trans out.2.1⟩,carry⟩
    · rintro t a _ _ ⟨ha,ma,stable⟩ go
      have atPc : a.cpu.RIP = pc := ma.pc.trans ip
      obtain ⟨r,c,o,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
        (atPc.symm ▸ site.original.bytes.1) ha.precise ha.dma ha.bar go
      exact ⟨_,c,PC.detour trip.trip (fun eq => site.skip (atPc.symm.trans eq))
        ⟨.enter ha trip,.enter trip.trip.delivery⟩ ⟨.leave trip,.leave trip.trip.restore⟩,
        ⟨ha.resume trip,ma.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,
        trip.consumes⟩

theorem payloadPlanString (sites : Tail store join test more stop op d)
    (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e x)
    (ip : x.cpu.RIP = store) (bp : x.cpu.GPR[5] = 0x123ffd0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 2 i x
      (fun j y => StringStep x y ∧ PayloadStore w e sig store join i x j y) := by
  apply (PC.followGuard (i := i) (sig := sig) he h (maskGuard sites ip)).history.bind (m := 1)
  rintro k z ⟨path,lt,hz,v,⟨out,df⟩,mt,fr⟩
  exact captureSave he path lt hz out df mt fr (saveGuard sites bp out)

end Kernel.Proofs.Direct.NicBar
