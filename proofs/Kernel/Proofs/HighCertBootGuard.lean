import Kernel.Proofs.HighCertBootFrame
import Kernel.Proofs.PlanHistory
import Kernel.Proofs.LoaderBoundaryDirectionGuard
import Kernel.Proofs.RunMacDevice
import Kernel.Proofs.ProcRecoveryPresent
import Kernel.Proofs.RegistryPCBoundary
import Kernel.Proofs.RegistryPCHigh
import Kernel.Proofs.HighCertSecure
import Kernel.Proofs.HighCertPrivate
import Kernel.Proofs.RegistryGdtTrace

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.HighCert
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem Trace.control {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {i : Nat} {b c : PlatformState} {o : StepObs} (h : Trace D J w e sig i b c o) :
    RunControl b := by
  cases h with
  | issue step =>
    refine ⟨?_,step.ready.cpu.masked⟩
    intro _
    change inText (view b).pc
    rw [step.same.pc,step.ip]
    exact step.site.bytes.1
  | enter ready trip => exact ⟨fun _ => trip.paused.restore.text,ready.cpu.masked⟩
  | leave _ trip =>
    refine ⟨?_,trip.paused.masked⟩
    intro _
    have ip : b.cpu.RIP = 0x207290 := trip.paused.rip
    rw [ip]
    unfold inText
    decide

end Kernel.Proofs.Direct.HighCert

namespace Kernel.Proofs.Registry.PC.High
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct
open Direct.LoaderBoundary (KeepsDirection)
open Direct.LoaderBoundary.Direction (Marked Preserves)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

inductive Guard (w : InitialWorld) (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Guard w D J 0 x Q
  | step {n x Q pc op} : Origin D J x pc op → HighCert.PublicAt w D x op →
      Preserves op → x.pc = pc → op.guard x →
      (∀ sample, NicExec.SafeJournal (op.eval x sample).write.journal) →
      (∀ sample, Guard w D J n ((op.eval x sample).apply x) Q) → Guard w D J (n+1) x Q

def Protected (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun k a c o => PC.framed (PC.Tracked J w e sig) k a c o ∧
    RunMac.BeforeStore e (raiseSignal (sig k) a)

abbrev Controlled (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun k a c o => Protected J w e sig k a c o ∧ RunControl a

variable {w : InitialWorld} {D : Addr → Prop} {J L : Addr → UInt8 → Prop}
  {op : Form} {pc : Addr} {x : View} {Q R : View → Prop} {n k : Nat}
  {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {a b c : PlatformState}
  {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem Origin.logMono (site : Origin D J x pc op) (f : ∀ p v, J p v → L p v) :
    Origin D L x pc op := by
  have change : HighCert.Recorded J x op → HighCert.Recorded L x op :=
    fun log sample p v mem out => f _ _ (log sample p v mem out)
  cases site with
  | direct s => exact .direct s
  | memory s log => exact .memory s (change log)
  | dma s log => exact .dma s (change log)

namespace Guard

omit [Kernel.Proofs.NetworkConfig] in
theorem issue (site : PC.Site (Marked Direct.Site) pc op) (ip : x.pc = pc) (g : op.guard x)
    (safe : ∀ sample, NicExec.SafeJournal (op.eval x sample).write.journal)
    (next : ∀ sample, Guard w D J n ((op.eval x sample).apply x) Q) :
    Guard w D J (n+1) x Q :=
  let origin : Origin D J x pc op := .direct ⟨site.original.1,site.skip⟩
  .step origin ((HighCert.Public.direct site.original.1.stable).atView origin.original.stable)
    site.original.2 ip g safe next

omit [Kernel.Proofs.NetworkConfig] in
theorem memory (site : PC.Site (Marked (HighCert.Site D)) pc op) (pub : HighCert.Public w op)
    (ip : x.pc = pc) (g : op.guard x)
    (log : ∀ sample p v, (p,v) ∈ (op.eval x sample).write.journal → ¬ Workspace p → J p v)
    (safe : ∀ sample, NicExec.SafeJournal (op.eval x sample).write.journal)
    (next : ∀ sample, Guard w D J n ((op.eval x sample).apply x) Q) :
    Guard w D J (n+1) x Q :=
  .step (.memory ⟨site.original.1,site.skip⟩ log) (pub.atView site.original.1.stable)
    site.original.2 ip g safe next

omit [Kernel.Proofs.NetworkConfig] in
theorem ofGuard (proof : LoaderBoundary.Direction.Guard n x Q) : Guard w D J n x Q := by
  induction proof with
  | done p => exact .done p
  | issue site ip g safe _ ih => exact .issue site ip g safe ih

omit [Kernel.Proofs.NetworkConfig] in
theorem original (proof : Guard w D J n x Q) : PublicTrack w D J n x Q := by
  induction proof with
  | done p => exact .done p
  | step site pub _ ip g _ _ ih => exact .step site pub ip g ih

omit [Kernel.Proofs.NetworkConfig] in
theorem logMono (proof : Guard w D J n x Q) (f : ∀ p v, J p v → L p v) :
    Guard w D L n x Q := by
  induction proof with
  | done p => exact .done p
  | step site pub df ip g safe _ ih => exact .step (site.logMono f) pub df ip g safe ih

omit [Kernel.Proofs.NetworkConfig] in
theorem bind (h : Guard w D J n x Q) (next : ∀ y, Q y → Guard w D J k y R) :
    Guard w D J (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | step site pub df ip g safe _ ih =>
    rw [Nat.succ_add]
    exact .step site pub df ip g safe fun sample => ih sample next

omit [Kernel.Proofs.NetworkConfig] in
theorem weaken (h : Guard w D J n x Q) (f : ∀ y, Q y → R y) : Guard w D J n x R :=
  h.bind (k := 0) fun y hy => .done (f y hy)

omit [Kernel.Proofs.NetworkConfig] in
theorem present (run : Guard w D J n x Q) (p : Present x.ram) :
    Guard w D J n x (fun y => Q y ∧ Present y.ram) := by
  induction run with
  | done q => exact .done ⟨q,p⟩
  | @step _ u _ _ op site pub df ip g safe _ ih =>
    exact .step site pub df ip g safe fun sample => ih sample fun a ha =>
      ProcRecovery.effectBacked u (op.eval u sample) a (p a ha)

omit [Kernel.Proofs.NetworkConfig] in
theorem direction (h : Guard w D J n x Q) : Guard w D J n x (KeepsDirection x Q) := by
  induction h with
  | done p => exact .done ⟨p,rfl⟩
  | step site pub df ip g safe _ ih =>
    refine .step site pub df ip g safe fun sample => ?_
    exact (ih sample).weaken fun _ post => ⟨post.1,post.2.trans (df _ sample)⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem iterate {cost limit : Nat} (I : Nat → View → Prop)
    (body : ∀ {i x}, i < limit → I i x → Guard w D J cost x (I (i+1)))
    {i x} (left : Nat) (count : i + left = limit) (h : I i x) :
    Guard w D J (cost * left) x (I limit) := by
  induction left generalizing i x with
  | zero =>
    have eq : i = limit := by omega
    exact .done (eq ▸ h)
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (body (by omega) h).bind fun _ next => ih (by omega) next

omit [Kernel.Proofs.NetworkConfig] in
theorem atPc (eq : x.pc = pc) (p : Guard w D J n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    Guard w D J n x Q := by
  rw [← eq] at p
  exact p

omit [Kernel.Proofs.NetworkConfig] in
theorem filterLog {m : Ram} {d : Direct.Write} (allow : HighCert.Allowed m d) :
    MacLog.Protected d.journal := by
  intro j v mem
  apply HighCert.Target.code (MacLog.cfg_imm j)
  cases d with
  | none => exact (List.not_mem_nil mem).elim
  | @store n p value =>
    obtain ⟨a,g⟩ := allow
    obtain ⟨l,hl,eq,_⟩ := (BusMemory.entry_iff p (MacLog.filterAddr j) value v).mp mem
    rw [← eq]
    rcases g.mapping with high | ⟨_,low⟩
    · exact .inr (high.byte hl)
    · exact .inl (low.byte l hl)

theorem beforeStore (step : HighCert.Witness D J w e sig i b c o x pc op)
    (safe : ∀ sample, NicExec.SafeJournal (op.eval x sample).write.journal) :
    RunMac.BeforeStore e (raiseSignal (sig i) b) := by
  obtain ⟨_,issued,_⟩ := step.bus
  refine ⟨.realizes issued.uniform.1 issued.raw,?_,?_⟩
  · rw [issued.log]
    exact filterLog issued.allowed
  · rw [issued.log]
    exact RunMac.Skip.ofWindows (safe _)

def Cursor (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (b : PlatformState) (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ a => HighCert.Ready w e a ∧ Frame RoleLoader.Area b.cpu.external a.cpu.external ∧
    ∃ x, Guard w (fun _ => False) J n x Q ∧ HighCert.Matches (fun _ => False) x (view a) ∧
      Frame (Resume.StableByte w) x.ram a.cpu.external

def RecordedStep (J : Addr → UInt8 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) : Check :=
  fun k a c o => Controlled J w e sig k a c o ∧ HighCert.Trace (fun _ => False) J w e sig k a c o

theorem normalRecorded (safe : HighCert.Protects w J) :
    Resume.Normal e sig (RecordedStep J w e sig) (Resume.Eligible sig)
      (Cursor J w e b Q) (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,mods,x,proof,hx,fr⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @step n x _ pc op site pub _ ip guard log cont =>
    have raised := h.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,step,post,carry⟩ := HighCert.ordinary h clear site.original ip hx guard
    obtain ⟨mods',rel,frame⟩ := step.result (LoaderBoundary.highPolicy (b := b)) mods fr
    have trace : HighCert.Trace (fun _ => False) J w e sig k a c o := .issue step
    have no : skip a := fun eq => site.skip ((hx.pc.trans ip).symm.trans eq)
    have seen : PC.Tracked J w e sig k a c o := ⟨⟨.inr trace,step.live safe pub⟩,.inr trace⟩
    exact ⟨n,c,o,rfl,trace.edge,⟨⟨⟨⟨⟨seen,Gdt.high trace⟩,no⟩,beforeStore step log⟩,trace.control⟩,trace⟩,
      ⟨post,mods',_,cont (reading e sig op k a),rel,frame⟩,carry⟩

theorem pausesRecorded (he : EnvValid c6iMetalLayout e) :
    Resume.Pauses e sig (RecordedStep J w e sig) (Resume.Eligible sig)
      (Cursor J w e b Q) (fun n => n = 0) := by
  rintro n k a ⟨h,mods,x,proof,hx,fr⟩ more go
  have no : skip a := fun eq => proof.original.next more (hx.pc.symm.trans eq)
  have ip : inText a.cpu.RIP := by
    cases proof with
    | done => exact (more rfl).elim
    | @step _ _ _ pc _ site _ _ hpc _ _ _ =>
      rw [show a.cpu.RIP = pc from hx.pc.trans hpc]
      exact site.original.bytes.1
  obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness h.cpu.world he h.cpu h.context ip
    h.precise h.dma h.bar go
  have en : HighCert.Trace (fun _ => False) J w e sig k a d o := .enter h trip
  have lv : HighCert.Trace (fun _ => False) J w e sig (k+1) d c r := .leave h trip
  have first : PC.Tracked J w e sig k a d o := ⟨⟨.inr en,.enter trip⟩,.inr en⟩
  have last : PC.Tracked J w e sig (k+1) d c r := ⟨⟨.inr lv,.leave trip⟩,.inr lv⟩
  have ret : skip d := by
    unfold skip
    rw [trip.trip.delivery.rip]
    decide
  have f := trip.trip.restore.frame
  have resume := LoaderBoundary.Matches.ofStable h.cpu.world (Live.resumeMatches trip) f
  have stay := f.mono (Q := RoleLoader.Area) fun _ hp =>
    LoaderBoundary.Inputs.stable h.cpu.world (.inr hp)
  exact ⟨_,c,trip.trip.detour
      ⟨⟨⟨⟨⟨first,Gdt.enter trip⟩,no⟩,.enter trip⟩,en.control⟩,en⟩
      ⟨⟨⟨⟨⟨last,Gdt.leave trip⟩,ret⟩,.leave trip⟩,lv.control⟩,lv⟩,
    ⟨h.resume trip,mods.trans stay,x,proof,hx.trans (resume.toHigh h.cpu.world f),fr.trans f⟩,
    trip.consumes⟩

theorem followRecorded (he : EnvValid c6iMetalLayout e) (h : LoaderBoundary.Linked w e b)
    (proof : Guard w (fun _ => False) J n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : HighCert.Protects w J) :
    Resume.PlanCost e sig (RecordedStep J w e sig) n i b
      (fun _ c => LoaderBoundary.Joined w e b Q c) := by
  have start : Cursor J w e b Q n i b :=
    ⟨h.toHigh,.refl _,x,proof,mt.toHigh h.cpu.world fr,fr⟩
  refine .segment (Inv := Cursor J w e b Q) (G := Resume.Eligible sig)
    (Next := fun n m => n = m+1) (Done := fun n => n = 0) start (normalRecorded safe)
    (pausesRecorded he) id (fun step => step) (fun done => done) ?_
  rintro _ _ _ rfl ⟨post,f,y,fin,my,hy⟩
  cases fin with
  | done result => exact ⟨h.afterHigh f post,f,y,result,.ofStable h.cpu.world my.direct hy,hy⟩

theorem followChecked (he : EnvValid c6iMetalLayout e) (h : LoaderBoundary.Linked w e b)
    (proof : Guard w (fun _ => False) J n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : HighCert.Protects w J) :
    Resume.PlanCost e sig (Controlled J w e sig) n i b
      (fun _ c => LoaderBoundary.Joined w e b Q c) :=
  (followRecorded (sig := sig) (i := i) he h proof mt fr safe).map fun _ _ _ _ _ step => step.1

theorem followFramed {P : Addr → Prop}
    (he : EnvValid c6iMetalLayout e) (h : LoaderBoundary.Linked w e b)
    (proof : Guard w (fun _ => False) J n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : HighCert.Protects w J) (keep : ∀ p, P p → ¬ Workspace p ∧ ∀ v, ¬ J p v)
    (stable : ∀ p, P p → Resume.StableByte w p) :
    Resume.PlanCost e sig (Controlled J w e sig) n i b
      (fun _ c => LoaderBoundary.Joined w e b
        (fun y => KeepsDirection x Q y ∧ Frame P x.ram y.ram) c) := by
  have plan := followRecorded (sig := sig) (i := i) he h proof.direction mt fr safe
  apply (plan.history.map (Q := Controlled J w e sig) (fun _ _ _ _ _ step => step.1)).weaken
  rintro _ c ⟨span,_,linked,area,y,result,my,hy⟩
  have real := span.fold (fun _ z => Frame P b.cpu.external z.cpu.external) (.refl _)
    fun _ _ _ _ prev _ step => prev.trans (step.2.frameOutside keep stable)
  refine ⟨linked,area,y,⟨result,?_⟩,my,hy⟩
  intro p hp
  exact (hy p (stable p hp)).symm.trans ((real p hp).trans (fr p (stable p hp)))

theorem followControlled (he : EnvValid c6iMetalLayout e) (h : LoaderBoundary.Linked w e b)
    (proof : Guard w (fun _ => False) J n x Q)
    (mt : LoaderBoundary.Matches x (view b)) (fr : Frame (Resume.StableByte w) x.ram b.cpu.external)
    (safe : HighCert.Protects w J) :
    Resume.PlanCost e sig (Controlled J w e sig) n i b
      (fun _ c => LoaderBoundary.Joined w e b (KeepsDirection x Q) c) :=
  followChecked he h proof.direction mt fr safe

end Guard
end Kernel.Proofs.Registry.PC.High
