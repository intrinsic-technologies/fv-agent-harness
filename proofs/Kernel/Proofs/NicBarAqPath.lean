import Kernel.Proofs.NicBarAqRun
import Kernel.Proofs.RunServiceAdminCopy
import Kernel.Proofs.FlowCertProtected

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry FlowCert
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

inductive AqPath : Nat → View → Prop
  | done {x} : AqPath 0 x
  | issue {n x pc op} : SafeSite x pc op → x.pc = pc → op.guard x →
      (∀ s m, Frame AqByte m ((op.eval x s).write.ram m)) →
      (∀ s, AqPath n ((op.eval x s).apply x)) → AqPath (n+1) x

namespace AqPath
variable {x : View} {n : Nat} {pc : Addr} {op : Form}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Nat} {b : PlatformState} {stage : Phase w} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem atPc (ip : x.pc = pc) (p : AqPath n ⟨pc,x.regs,x.flags,x.ram⟩) : AqPath n x := by
  rw [← ip] at p
  exact p

omit [Kernel.Proofs.NetworkConfig] in
theorem read (site : Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (clean : ∀ s, (op.eval x s).write = .none)
    (rest : ∀ s, AqPath n ((op.eval x s).apply x)) : AqPath (n+1) x := by
  refine .issue (.inl ⟨site,?_⟩) ip g ?_ rest
  · intro s
    rw [clean]
    intro _ _ hit
    cases hit
  · intro s m
    rw [clean]
    exact .refl _

omit [Kernel.Proofs.NetworkConfig] in
theorem store (h off : Nat) (m : Ram) (v : BitVec n) (fit : off+n/8 ≤ 64) :
    Frame AqByte m (memStore m (Tx.adminSqEntryAddr h + bump off) v) := by
  have base : (Tx.adminSqEntryAddr h).toNat = 0x1601000+64*(h%32) :=
    addr_nat (n := 0x1601000+64*(h%32)) (by omega)
  have here := addr_sum (Tx.adminSqEntryAddr h) off (by omega)
  unfold bump
  refine Frame.afterWrite _ _ _ (.refl _) (by omega) ?_
  intro p hp lo hi
  unfold AqByte ConfigBytes EventPage RunService.RxRegion Window at hp
  omega

def Cursor (stage : Phase w) (e : PlatformEnv) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n i b => ProtectedCursor stage e Q n i b ∧ ∃ x, AqPath n x ∧ Matches x (view b)

def CheckStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => PC.protect (FlowCert.Guarded w e sig) k a c o ∧ AqQuiet e sig k a c o

theorem retired (site : SafeSite x pc op) (ip : x.pc = pc) (guard : op.guard x)
    (keep : ∀ sample m, Frame AqByte m ((op.eval x sample).write.ram m))
    (h : Live.Ready w e b) (back : DmaBacked b.cpu.external)
    (clear : ¬ Resume.Pending b) (mt : Matches x (view b)) :
    ∃ m, retiredMemory e b = some m ∧ Frame AqByte b.cpu.external m := by
  obtain ⟨g,eq⟩ := RunService.AdminPath.localForm site mt guard
  have atSite : b.cpu.RIP = pc := mt.pc.trans ip
  obtain ⟨t,hit⟩ := ordinaryStep (op := op) h back clear (atSite.symm ▸ site.base) g
  refine ⟨_,hit.step.ram,?_⟩
  rw [hit.raw.bus,Write.projection,eq]
  exact keep _ _

theorem normal : Resume.Normal e sig (CheckStep w e sig) (Resume.Eligible sig)
    (Cursor stage e Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨prog,x,proof,hx⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x pc op site ip g keep rest =>
    have h := prog.1
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    have atSite : a.cpu.RIP = pc := hx.pc.trans ip
    obtain ⟨guard,eq⟩ := RunService.AdminPath.localForm site hx g
    obtain ⟨c,o,sample,edge,step,_,_,_,res,_⟩ :=
      FlowCert.advance (op := op) (sig := sig) (i := k) (stage := stage)
        h prog.2.1 prog.2.2.1 clear (atSite.symm ▸ site.base) guard
    rw [eq] at res
    obtain ⟨m,ret,fr⟩ := retired site ip g keep raised
      ((raised_fields (sig k) a).2.2.2.2.1.symm ▸ prog.2.2.1)
      clear (by rw [view_raise]; exact hx)
    rw [(raised_fields (sig k) a).2.2.2.2.1] at fr
    obtain ⟨l,d,r,rank,edge',seen,next,carry⟩ := protectedNormal prog more blocked
    obtain rfl := Nat.succ.inj rank
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans edge')
    exact ⟨_,_,_,rfl,edge,⟨seen,step.quiet.2.2,m,ret,fun _ => fr⟩,
      ⟨next,_,rest sample,(hx.apply _).trans res⟩,carry⟩

theorem pauses (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (CheckStep w e sig) (Resume.Eligible sig)
      (Cursor stage e Q) (fun n => n = 0) := by
  rintro n k a ⟨⟨h,pre,back,z,prog,hz,mem⟩,x,proof,hx⟩ more go
  have no : PC.skip a := fun eq => prog.next more (hz.pc.symm.trans eq)
  have ip : inText a.cpu.RIP := by
    cases prog with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ =>
      rw [show a.cpu.RIP = pc from hz.pc.trans hpc]
      exact site.original.base.elim (fun s => s.bytes.1) (fun s => s.bytes.1)
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip
    h.precise h.dma h.bar go
  obtain ⟨_,after,back',kept⟩ := phasePause (stage := stage) h pre back trip
  have ring : d.cpu.CPL = 0 := by rw [trip.enter.cpu]; exact trip.raised.core.priv
  refine ⟨_,c,trip.trip.detour ?_ ?_,
    ⟨⟨h.resume trip,after,back',z,prog,hz.trans (Live.resumeMatches trip),mem.trans kept⟩,
      x,proof,hx.trans (Live.resumeMatches trip)⟩,trip.consumes⟩
  · exact ⟨⟨⟨⟨.enter trip,h.cpu.core.priv,.enter trip⟩,NicExec.SafeJournal.enter trip.trip.delivery⟩,
      no⟩,AqQuiet.ofQuiet (.enter h trip)⟩
  · refine ⟨⟨⟨⟨.leave trip,ring,.leave trip⟩,NicExec.SafeJournal.leave trip.trip.restore⟩,
      ?_⟩,AqQuiet.ofQuiet (.leave trip)⟩
    unfold PC.skip
    rw [trip.trip.delivery.rip]
    decide

theorem follow (stage : Phase w) (he : EnvValid c6iMetalLayout e)
    (h : Live.Ready w e b) (pre : stage.pre b) (back : DmaBacked b.cpu.external)
    (proof : AqPath n (view b)) (prog : PC.GuardPath n (view b) Q) :
    Resume.PlanCost e sig (CheckStep w e sig) n i b
      (fun _ c => Live.Ready w e c ∧ stage.pre c ∧ DmaBacked c.cpu.external ∧
        ∃ y, Q y ∧ Matches y (view c) ∧ Frame stage.kept y.ram c.cpu.external) := by
  have init : Cursor stage e Q n i b :=
    ⟨⟨h,pre,back,_,prog,.refl _,Frame.refl _⟩,_,proof,.refl _⟩
  refine .segment (Inv := Cursor stage e Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0)
    init normal (pauses he) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨⟨post,after,back',y,fin,matchY,kept⟩,_⟩
  cases fin with
  | done result => exact ⟨post,after,back',y,result,matchY,kept⟩

end AqPath
end Kernel.Proofs.Direct.NicBar
