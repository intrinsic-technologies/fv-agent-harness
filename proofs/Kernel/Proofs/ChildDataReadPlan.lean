import Kernel.Proofs.ChildDataReadCommit
import Kernel.Proofs.ChildRowReadCommit
import Kernel.Proofs.ChildRowWide
import Kernel.Proofs.ChildRowReturn
import Kernel.Proofs.ProcessPipeVectorRowsHeaderPrefix

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildData.Measured
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.SysRead.Secure.Vector (Picked Pointer)
open Kernel.Proofs.Direct.ProcessPipeVector.Rows (Decoded)
open Kernel.Proofs.Direct.ProcessPipeVector.Rows.Wide (PrefixTrack)
open Kernel.Proofs.Direct.ChildRow (SingleStep ReadEdges)
open Kernel.Proofs.Direct.ChildVector (selected16)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {j t : Nat} {i p q : Fin 16} {s ret : Addr}
  {x : View} {o : StepObs}

def Edges (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (j : Nat) (a : PlatformState) : Check := fun t b c o =>
  ReadEdges w e sig i j a t b c o ∧
  ∀ p, selected16 (view a).ram i (view a).regs[6] p false →
    SingleStep a.cpu.external t b c o

def Answer (i : Fin 16) (s ret : Addr) (x y : View) : Prop :=
  SysRead.Post i s ret x y ∧ ∀ p, selected16 x.ram i x.regs[6] p false →
    SysRead.PipeResult i p s ret x y

omit [Kernel.Proofs.NetworkConfig] in
private theorem unique (one : selected16 x.ram i x.regs[6] p false)
    (two : selected16 x.ram i x.regs[6] q false) : p = q := by
  obtain ⟨d,g,fd,num,_,obj⟩ := one
  obtain ⟨f,h,ff,num',_,obj'⟩ := two
  have eq := congrArg BitVec.toNat (fd.symm.trans ff)
  simp only [bump,BitVec.toNat_ofNat] at eq
  have df : d = f := Fin.ext (by omega)
  subst f
  have gh : g = h := Fin.ext (Nat.add_right_cancel (num.symm.trans num'))
  subst h
  exact Fin.ext (obj.symm.trans obj')

private theorem passive (hw : valid w)
    (step : CodeCheck (fun _ => False) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig
      (TameKcR (i ≠ 0) ChildKeep.Wide.ParkKeep e sig) t b c o) :
    Edges w e sig i j a t b c o ∧ Frame ChildKeep.AllRows b.cpu.external c.cpu.external := by
  have tame := step.check
  have old : CodeCheck (fun _ => False) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig
      (TameKcR (i ≠ 0) ChildKeep.ParkKeep e sig) t b c o :=
    ⟨⟨step.1.1,⟨fun q v mem hq => tame.1.1 q v mem
      (ChildKeep.Wide.ParkKeep.old hq),tame.1.2⟩,tame.2⟩,step.2⟩
  have rows := ChildRow.passiveRead (i := i) (start := a) (u := j) hw old
  have all := ChildKeep.Wide.ParkKeep.trap step.1.1.1 hw tame.1.1
  have frame := ChildKeep.Wide.AllRows.narrow (ChildKeep.Wide.ParkKeep.rows all)
  exact ⟨⟨⟨⟨rows.1,ChildKeep.Wide.ParkKeep.headers all⟩,rows.2⟩,
    fun _ _ => SingleStep.frame frame⟩,frame⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem picked (hw : valid w) (h : SysRead.Caller s ret x)
    (st : SysRead.Stack s) (ctx : SysRead.Resident x.ram i)
    (arg : x.regs[7] = Transport.proc .pinned i)
    (sel : selected16 x.ram i x.regs[6] p false) :
    ∃ pending n, 0 < n ∧ PrefixTrack w (i ≠ 0) i n x
      (Picked pending (Decoded i x) (Answer i s ret x)) := by
  obtain ⟨d,g,fd,num,kind,obj⟩ := sel
  have slot := (DwordCompare.Write.slotValue x.ram i d).trans num
  have used : SysRead.Used i x g := ⟨d,fd,slot⟩
  change SysRead.tag x.ram g = 3 at kind
  change (SysRead.object x.ram g).toNat = p.val at obj
  obtain ⟨pending,k,run⟩ := ProcessPipeVector.Rows.Wide.Prefix.runPicked
    ProcessPipeVector.Rows.Wide.pieces hw (C := i ≠ 0) id h st ctx arg obj
  have body : PrefixTrack w (i ≠ 0) i (22+(4+SysRead.checks (SysRead.tag x.ram g))+k)
      x (Picked pending (Pointer p) (SysRead.PipeResult i p s ret x)) := by
    refine SlotModel.HighCert.ATrackTP.bind (SlotModel.HighCert.ATrackTP.ofStack
      (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.branch (j := g) h st arg fd slot)
      ChildKeep.Wide.park_kstack) ?_
    rintro y ⟨pc,entry⟩
    rw [kind] at pc
    exact run pc entry
  have selected : selected16 x.ram i x.regs[6] p false := ⟨d,g,fd,num,kind,obj⟩
  refine ⟨pending,22+(4+SysRead.checks (SysRead.tag x.ram g))+k,by omega,?_⟩
  refine (SlotModel.HighCert.ATrackTP.keep body).weaken ?_
  rintro y ⟨picked,kept⟩
  have decode (ptr : Pointer p y) : Decoded i x y := by
    intro q actual
    rw [← Pointer.eq (q := q) ptr actual]
    exact selected
  have finish (z : View) (out : SysRead.PipeResult i p s ret x z)
      (preserved : ∀ f, (peek y.ram f).isSome → (peek z.ram f).isSome) :
      Answer i s ret x z := by
    have effect := SysRead.ReadEffect.of_pipe used kind obj out
    refine ⟨⟨effect.back,effect,fun f hf => preserved f (kept f hf)⟩,?_⟩
    intro q sel
    rw [← unique selected sel]
    exact out
  cases pending
  · exact finish y picked (fun _ h => h)
  change SysRead.ReadStop true (SysRead.PipeResult i p s ret x) y ∧ Pointer p y at picked
  exact ⟨picked.1.map finish,decode picked.2⟩

theorem plan (he : EnvValid c6iMetalLayout e)
    (ready : SlotModel.HighCert.Ready w e a) (seg : Trap.Segments a)
    (h : SysRead.Caller s ret (view a)) (st : SysRead.Stack s)
    (ctx : SysRead.Resident a.cpu.external i) (fs : SysRead.Files w a.cpu.external)
    (arg : (view a).regs[7] = Transport.proc .pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ m, 0 < m ∧ Resume.PlanCost e sig (Edges w e sig i j a) m j a
      (ReadResult w e a (Answer i s ret (view a))) := by
  by_cases selected : ∃ p, selected16 (view a).ram i (view a).regs[6] p false
  case neg =>
    obtain ⟨n,pos,raw⟩ := ChildRow.wideScalar ChildRow.readCommit
      ProcessPipeVector.Rows.Wide.lookup (sig := sig) (j := j) (C := i ≠ 0)
      he ready seg id h st ctx fs arg hret kc
    refine ⟨n,pos,(raw.map (Q := Edges w e sig i j a)
      (fun _ _ _ _ _ hit => ⟨hit,fun p sel => (selected ⟨p,sel⟩).elim⟩)).weaken ?_⟩
    rintro _ _ ⟨⟨rd,segments,kept,data,cache,back,z,res,same,stable⟩,code⟩
    exact ⟨⟨rd,segments,kept,data,cache,back,z,
      ⟨res,fun p sel => (selected ⟨p,sel⟩).elim⟩,same,stable⟩,code⟩
  obtain ⟨row,sel⟩ := selected
  obtain ⟨pending,n,pos,cert⟩ := picked ready.world h st ctx arg sel
  have handler : Trap.Handler w e sig := Trap.handler he
  have safe := SlotModel.UserCopy.Bulk.slotStores.protects ready.world true i
  have code := ATrackTP.trapCodeR (e := e) (sig := sig) cert
  have path := followCodeK (I := fun _ _ => True) (i := j) code handler
    ready seg (.refl _) (.refl _) safe Direct.HighCert.Policy.none trivial
    (fun irq => TameKcR.pause irq fun _ h => ChildKeep.Wide.ParkKeep.nmi h) kc
  let P : Check := fun t b c o => Edges w e sig i j a t b c o ∧
    Frame ChildKeep.AllRows b.cpu.external c.cpu.external
  have initial : Resume.PlanCost e sig P n j a
      (ReadResult w e a (Picked pending (Decoded i (view a)) (Answer i s ret (view a)))) := by
    refine (path.map (Q := P) (fun _ _ _ _ _ step => passive ready.world step)).weaken ?_
    rintro _ _ ⟨⟨_,res⟩,cc⟩
    exact ⟨res,cc⟩
  cases pending
  · exact ⟨n,pos,initial.map fun _ _ _ _ _ step => step.1⟩
  refine ⟨n+16,by omega,Resume.PlanCost.bind (m := 16)
    (initial.history.map (Q := Edges w e sig i j a) (fun _ _ _ _ _ step => step.1)) ?_⟩
  rintro l b ⟨pre,_,⟨⟨ready',seg',kept,data,cache,back,y,stop,same,fr⟩,kc'⟩⟩
  have early : Frame ChildKeep.AllRows a.cpu.external b.cpu.external :=
    pre.fold (fun _ d => Frame ChildKeep.AllRows a.cpu.external d.cpu.external) (.refl _)
      fun _ _ _ _ old _ step => old.trans step.2
  have baseline : Frame ChildKeep.AllRows a.cpu.external y.ram := by
    intro d hd
    have eq := same.mem d (Direct.HighCert.Support.inputs _ (FsRun.Records.input hd.records))
    exact eq.symm.trans (early d hd)
  change SysRead.ReadStop true (Answer i s ret (view a)) y ∧ Decoded i (view a) y at stop
  obtain ⟨stop,lookup⟩ := stop
  unfold SysRead.ReadStop at stop
  rw [ite_eq_left rfl] at stop
  obtain ⟨p,len,sp,ret',x,pc,ptr,bx,pos',cap,le,call,stk,rsp,words,done⟩ := stop
  have entry : ConsumeEntry p len y := ⟨pc,ptr,bx,pos',cap,le⟩
  have read := readCommit (C := i ≠ 0) (j := l) (test := fun _ _ _ _ => True)
    (ChildRow.avoidHeaders (ReadKeep.parked.avoid p)) handler safe ready' seg' same fr kc'
    entry (fun _ => trivial)
  refine Resume.PlanCost.bind (m := 10)
    (Resume.PlanCost.map read (Q := Edges w e sig i j a) ?_) ?_
  · intro _ _ _ _ _ step
    obtain ⟨old,hdr⟩ := step.1.1.headers ready.world
    have rows := ChildRow.activeRead pre (lookup p ptr) old
    exact ⟨⟨⟨rows.1,hdr⟩,rows.2⟩,fun _ _ => SingleStep.pre baseline step.1.2⟩
  rintro k c ⟨⟨post,seg'',kept',data',cache',back',z,commit,same',fr'⟩,kc''⟩
  have tail := ChildRow.returnRead (w := w) (C := i ≠ 0)
    (J := SlotModel.UserCopy.Bulk.slotStores true i) ChildKeep.Wide.park_kstack
    call stk rsp words bx commit done
  have guard : StackCopy.Certifies (fun _ _ _ _ => True) (fun _ => False) Trap.Segments w
      (fun _ => False) e sig := ⟨fun _ => trivial,fun h => h.elim⟩
  have path' := followCodeUK (I := fun _ _ => True) (i := k)
    (ATrackUS.trapCodeS (e := e) (sig := sig) tail)
    handler post seg'' same' fr' safe Direct.HighCert.Policy.none trivial
    (fun pause => TameKcS.pause pause fun _ h => ChildKeep.Wide.ParkKeep.nmi h) kc'' guard
  refine Resume.PlanCost.weaken (Resume.PlanCost.map path' ?_) ?_
  · intro t d f o _ step
    have cmd := step.1
    exact (passive (a := a) (i := i) (j := j) (e := e) (sig := sig) (t := t)
      (b := d) (c := f) (o := o) ready.world ⟨⟨cmd.1.1,cmd.1.2.1.1⟩,cmd.2⟩).1
  rintro _ _ ⟨⟨_,last,segments,kept'',data'',cache'',back'',result⟩,cc⟩
  exact ⟨⟨last,segments,(kept.trans kept').trans kept'',(data.trans data').trans data'',
    (cache.trans cache').trans cache'',fun q hq => back'' q (back' q (back q hq)),result⟩,cc⟩

end Kernel.Proofs.Direct.ChildData.Measured
