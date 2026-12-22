import Kernel.Proofs.ProcessOutRenameResolveWalk
import Kernel.Proofs.ProcessOutRemoveFrame
import Kernel.Proofs.SlotModelJournalFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.RenameRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.SymbolRegions
open Kernel.Proofs.Registry.PC
open LoaderBoundary (Avoids AvoidCert)
open NetRun.DenialVisit (Widen)
open ProcessFiles
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

abbrev Keep := Widen Journal.kept

inductive Steps : Nat → View → (View → Prop) → Prop where
  | done {x : View} {Q : View → Prop} : Q x → Steps 0 x Q
  | issue {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form} :
      Avoid.OtherSite pc op → x.pc = pc → op.guard x →
      (∀ q, Avoids Keep (op.eval x q).write.journal) →
      (∀ q, Update x.ram ((op.eval x q).apply x).ram) →
      (∀ q, Steps n ((op.eval x q).apply x) Q) → Steps (n+1) x Q

variable {x : View} {Q R : View → Prop} {n l : Nat} {pc : Addr} {m r : Ram}

omit [Kernel.Proofs.NetworkConfig] in
theorem Steps.atPc (eq : x.pc = pc) (h : Steps n ⟨pc,x.regs,x.flags,x.ram⟩ Q) :
    Steps n x Q := by
  rw [← eq] at h
  exact h

omit [Kernel.Proofs.NetworkConfig] in
theorem Steps.bind (h : Steps n x Q) (next : ∀ y, Q y → Steps l y R) :
    Steps (n+l) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | issue site ip guard safe upd _ ih =>
    rw [Nat.succ_add]
    exact .issue site ip guard safe upd fun q => ih q next

omit [Kernel.Proofs.NetworkConfig] in
theorem Steps.weaken (h : Steps n x Q) (f : ∀ y, Q y → R y) : Steps n x R :=
  h.bind (l := 0) fun y hy => .done (f y hy)

omit [Kernel.Proofs.NetworkConfig] in
theorem ofMetadata (h : Frame FsRun.Metadata m r) : Update m r :=
  .of_agree (MetaAgree.of_agreeOn (reads := ramfsInvSupport)
    (FsRun.metadata_agreement h) (by simp [ramfsInvSupport]))

omit [Kernel.Proofs.NetworkConfig] in
theorem quiet (h : ResolveWalk.Cert n x Q) : Steps n x Q := by
  induction h with
  | done q => exact .done q
  | @issue _ z _ _ op site ip guard safe _ ih =>
    exact .issue site ip guard (fun q => (safe q).mono fun _ => Or.inl)
      (fun q => ofMetadata (SlotModel.SysTransition.journalFrame (z := (op.eval z q).write) _
        (fun p v mem hp => (safe q).2 p v mem (.inr hp)))) ih

omit [Kernel.Proofs.NetworkConfig] in
theorem releasing {i : Nat} (lo : 4 ≤ i) (hi : i < 256)
    (cert : Avoid.OtherCert (PutKept m i) n x Q) (fr : Frame (PutKept m i) m x.ram) :
    Steps n x Q := by
  induction cert with
  | done q => exact .done q
  | @issue _ z _ _ op site ip guard safe _ ih =>
    have off : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
      fieldAddr_toNat hi (c := 28) (by decide)
    have eq : inoNlink z.ram i = inoNlink m i := by
      have := inodeAddr_bounds hi
      refine fr.load (a := inodeAddr i + 28) (n := 32) ⟨by omega,by omega,?_⟩
      intro p l r
      exact .inr ⟨by unfold Window; omega,.inr (.inl (by unfold Window; omega))⟩
    have step (q : Sample) : Frame (PutKept m i) z.ram ((op.eval z q).apply z).ram :=
      SlotModel.SysTransition.journalFrame (z := (op.eval z q).write) _ (safe q).2
    refine .issue site ip guard (fun q => (safe q).mono fun _ => Or.inl) ?_
      (fun q => ih q (fr.trans (step q)))
    intro q
    apply PutKept.update lo hi
    exact (step q).mono fun _ hp => by unfold PutKept at hp ⊢; rwa [eq] at hp

def Step : Check := fun _ a c _ => Update a.cpu.external c.cpu.external

omit [Kernel.Proofs.NetworkConfig] in
theorem span {e : PlatformEnv} {sig : SignalSchedule} {a c : PlatformState}
    (path : Span e sig Step n a l c) : Update a.cpu.external c.cpu.external :=
  path.fold (fun _ d => Update a.cpu.external d.cpu.external)
    ⟨fun _ _ _ _ _ => rfl,id⟩ fun _ _ _ _ old _ hit => old.trans hit

open SlotModel SlotModel.FsRun.Resolve
open Registry.PC.Avoid (OtherCursor otherNormal logged pause)
open RunGuardCold.Fresh (SegEnd)

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => WalkTickX w e sig k a c o ∧ Step k a c o

def Cursor (w : InitialWorld) (e : PlatformEnv) (b : PlatformState)
    (Q : View → Prop) : Resume.Assertion Nat :=
  fun n _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept b c ∧ DataKept b c ∧
      c.cpu.MXCSR = b.cpu.MXCSR ∧ ∃ x, Steps n x Q ∧ Matches x (view c)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k : Nat} {a b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem input (p : Addr) (h : Keep p) : Inputs p :=
  Widen.input (fun _ => Journal.kept_input) p h

theorem Steps.normal :
    Resume.Normal e sig (Tick w e sig) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n m => n = m+1) (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more blocked
  cases proof with
  | done => exact (more rfl).elim
  | @issue n x _ pc op site hpc guard safe upd cont =>
    let dst : View → Prop := fun y => Update x.ram y.ram ∧ Steps n y Q
    have one : PhysicalJournal.Cert 1 x dst :=
      .issue site hpc guard safe fun q => .done ⟨upd q,cont q⟩
    have cur : OtherCursor Keep w e b dst 1 k a := ⟨h,seg,kept,data,mx,x,one,mt⟩
    obtain ⟨m,c,o,mv,edge,tick,⟨post,sc,kp,dk,reg,y,last,rel⟩,carry⟩ :=
      otherNormal (sig := sig) input cur (by decide) blocked
    obtain rfl : m = 0 := by omega
    cases last with
    | done out =>
      have before : Update a.cpu.external x.ram :=
        ofMetadata fun p hp => (mt.mem p (PrepCopy.Pipe.metaInput hp)).symm
      have after : Update y.ram c.cpu.external :=
        ofMetadata (rel.mem.mono fun _ => PrepCopy.Pipe.metaInput)
      exact ⟨n,c,o,rfl,edge,⟨tick,(before.trans out.1).trans after⟩,
        ⟨post,sc,kp,dk,reg,y,out.2,rel⟩,carry⟩

theorem Steps.pauses (handler : KernelHandler w e sig) :
    Resume.Pauses e sig (Tick w e sig) (Resume.Eligible sig) (Cursor w e b Q)
      (fun n => n = 0) := by
  rintro n k a ⟨h,seg,kept,data,mx,x,proof,mt⟩ more go
  have both : inText a.cpu.RIP ∧ skip a ∧ a.cpu.RIP ≠ Direct.FsRun.lm.rxCopyEntryPc := by
    cases proof with
    | done => exact (more rfl).elim
    | @issue _ _ _ pc _ site hpc _ _ _ _ =>
      have atSite : a.cpu.RIP = pc := mt.pc.trans hpc
      refine ⟨?_,fun eq => site.1.skip (atSite.symm.trans eq),fun eq => site.2 (atSite.symm.trans eq)⟩
      rw [atSite]
      exact site.1.original.site.bytes.1
  obtain ⟨ip,no,other⟩ := both
  obtain ⟨d,c,o,r,p⟩ := handler h seg.segments ip go
  obtain ⟨keep,res⟩ := SlotModel.Kept.resume h p.ready p.trip p.mx
  have leave : skip d ∧ d.cpu.RIP ≠ Direct.FsRun.lm.rxCopyEntryPc := by
    unfold skip
    rw [p.trip.delivery.rip]
    decide
  have enter := pause ResolveWalk.input (.enter p) ⟨fun _ => ip,h.masked⟩
  have exit := pause ResolveWalk.input (.leave p) (Journal.entered p)
  exact ⟨_,c,p.trip.detour
    ⟨⟨⟨pause input (.enter p) ⟨fun _ => ip,h.masked⟩,no⟩,other⟩,
      ofMetadata (enter.frame.mono fun _ => Or.inr)⟩
    ⟨⟨⟨pause input (.leave p) (Journal.entered p),leave.1⟩,leave.2⟩,
      ofMetadata (exit.frame.mono fun _ => Or.inr)⟩,
    ⟨p.ready,p.kernel seg,kept.trans keep,data.trans p.data,
      (Direct.Schedule.pauses_mxcsr p.kernelDetour.span).trans mx,x,proof,mt.trans res⟩,p.consumes⟩

theorem Steps.follow (base : PlatformState) (handler : KernelHandler w e sig)
    (rd : SlotModel.Ready w e a) (ks : KernelState a) (hm : restricted w a.cpu.external)
    (mt : Matches x (view a)) (cert : Steps n x Q) :
    Resume.PlanCost e sig Step n k a (fun j b =>
      Span e sig (KernelChecked w e sig) k a j b ∧ SegEnd w e sig base k a j b ∧
      restricted w b.cpu.external ∧ ∃ y, Q y ∧ Matches y (view b)) := by
  have start : Cursor w e a Q n k a := ⟨rd,ks,.refl _,.refl _,rfl,x,cert,mt⟩
  have path : Resume.PlanCost e sig (Tick w e sig) n k a
      (fun _ c => SlotModel.Ready w e c ∧ KernelState c ∧ SlotModel.Kept a c ∧ DataKept a c ∧
        c.cpu.MXCSR = a.cpu.MXCSR ∧ ∃ y, Q y ∧ Matches y (view c)) := by
    refine .segment (Inv := Cursor w e a Q) (G := Resume.Eligible sig)
      (Next := fun n m => n = m+1) (Done := fun n => n = 0) start Steps.normal
      (Steps.pauses handler) id (fun step => step) (fun done => done) ?_
    rintro _ _ _ rfl ⟨post,sc,kp,dk,mx,y,fin,my⟩
    cases fin with
    | done result => exact ⟨post,sc,kp,dk,mx,y,result,my⟩
  refine (path.history.map (Q := Step) fun _ _ _ _ _ hit => hit.2).weaken ?_
  rintro j c ⟨route,_,post,kernel,kp,data,mx,out⟩
  have walk := route.map (Q := WalkTick w e sig) fun _ _ _ _ _ hit => walkKept hit.1
  have steps := walk.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.kernel
  have ticks := walk.map (Q := RunGuardCold.Fresh.Tick w e sig base)
    fun _ _ _ _ _ hit => SlotModel.FsRun.FamilyFiles.walkFreshTick base rd.world hit
  have back : Direct.HighCert.Backing a.cpu.external c.cpu.external :=
    steps.fold (fun _ z => Direct.HighCert.Backing a.cpu.external z.cpu.external) (fun _ hp => hp)
      fun _ _ _ _ prev edge hit p hp => SlotModel.HighCert.replayPresent edge hit.replays p (prev p hp)
  exact ⟨steps,⟨ticks,post,kernel,kp,data,back,UserRun.TableFrame.block steps,
    fun old => KernelChecked.memory steps rd post kp old,fun old => old.block steps,
    fun v => by rw [mx]; exact v⟩,walkRestricted walk hm,out⟩

end Kernel.Proofs.Direct.ProcessOutside.RenameRun
