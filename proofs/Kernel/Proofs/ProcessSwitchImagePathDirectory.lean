import Kernel.Proofs.FamilyFilesDentsHandlerFilter

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept SegEnd)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open Direct.LoaderBoundary (AvoidCert)
open VisitStatPath (VTick OutStepS vFollowLeaf vOutPlanS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
set_option pp.structureInstances false

def DirectoryStep (slot : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) :
    Check := fun t a c o =>
  Direct.NetRun.DenialVisit.Leaf HistKept w e sig t a c o ∨ DentsLeaf w e sig t a c o ∨
    OutStepS w e sig slot t a c o

abbrev DirectoryTick (slot : Fin 16) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) := VTick (DirectoryStep slot w e sig) w e sig b

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

section
variable {b h a c : PlatformState} {slot : Fin 16} {j i l k : Nat} {n : BitVec 16} {o : StepObs}

private theorem directoryOrdinary (hw : valid w) (s : Direct.NetRun.DenialVisit.Leaf HistKept w e sig k a c o) :
    DirectoryTick slot w e sig b k a c o := by
  have tick : RunGuardCold.Fresh.Tick w e sig b k a c o := .inr (.inl (leafHistory s))
  exact ⟨.inl s,tick.park hw,tick.strong.2⟩

private theorem DentsCount.emitPath (count : DentsCount j (view a)) (pc : (view a).pc = 0x2044ea)
    (room : j < 56) (hi : i < 256) (idx : (view a).regs[15].setWidth 32 = BitVec.ofNat 32 i)
    (fd : DentsInput w e slot h) (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external)
    (seg : SegEnd w e sig b l h k a)
    (base : DentsBase (view h).regs (view h).ram n (view a).ram) :
    ∃ cost, Resume.PlanCost e sig (DirectoryTick slot w e sig b) cost k a
      (DentsMore w e sig b (view h).regs (view h).ram n j k a) := by
  have start := vFollowLeaf (B := DirectoryStep slot w e sig) (base := b) (k := k) handler seg.ready
    seg.kernel (fun hit => .inl hit) (count.call pc room idx)
  suffices ∃ len, Resume.PlanCost e sig (DirectoryTick slot w e sig b) (9+len) k a
      (DentsMore w e sig b (view h).regs (view h).ram n j k a) by
    obtain ⟨len,path⟩ := this
    exact ⟨9+len,path⟩
  apply RunGuardCold.Cost.bindVariable start
  rintro u d ⟨_,front,x,fill,mt⟩
  have call := fill.transfer mt
  have before := seg.trans front
  have ctx := fd.ctx.afterDents before (base.after call.frame).frame
  have run := vOutPlanS (B := DirectoryStep slot w e sig) (base := b) (k := u) handler ctx.ready
    front.kernel (filesRestricted before ctx.ready.world hm) fd.entry.slot
    (fun hit => .inr (.inr hit)) (call.trackS room w slot)
  suffices ∃ len, Resume.PlanCost e sig (DirectoryTick slot w e sig b) (Direct.Fill.cost 72+len) u d
      (DentsMore w e sig b (view h).regs (view h).ram n j k a) by
    obtain ⟨len,path⟩ := this
    exact ⟨Direct.Fill.cost 72+len,path⟩
  apply RunGuardCold.Cost.bindVariable run
  rintro v f ⟨memset,y,post,rel⟩
  have clear := call.cleared room post rel
  obtain ⟨cost,path⟩ := clear.recordV (b := b) (k := v) handler memset.ready memset.kernel base room hi
  refine ⟨cost,(path.map (Q := DirectoryTick slot w e sig b)
    fun _ _ _ _ _ hit => directoryOrdinary ctx.ready.world hit).weaken ?_⟩
  rintro t g ⟨tail,loop⟩
  exact ⟨(front.trans memset).trans tail,loop⟩

end

section
variable {b h : PlatformState} {slot : Fin 16} {l : Nat} {n : BitVec 16}

private theorem DentsLoop.batchPath {j k : Nat} {a : PlatformState}
    (loop : DentsLoop (view h).regs (view h).ram n j (view a))
    (fd : DentsInput w e slot h) (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external)
    (seg : SegEnd w e sig b l h k a) :
    ∃ cost, Resume.PlanCost e sig (DirectoryTick slot w e sig b) cost k a
      (DentsPacked w e sig b n l h) := by
  obtain ⟨cost,_,scan⟩ := loop.findV (b := b) (k := k) handler seg.ready seg.kernel
  have search := scan.map (Q := DirectoryTick slot w e sig b) fun _ _ _ _ _ hit =>
    directoryOrdinary seg.ready.world hit
  suffices ∃ len, Resume.PlanCost e sig (DirectoryTick slot w e sig b) (cost+len) k a
      (DentsPacked w e sig b n l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨cost+len,path⟩
  apply RunGuardCold.Cost.bindVariable search
  rintro u c ⟨front,mem,count,choice⟩
  have base := loop.base.after (mem.mono fun _ hp => hp.1)
  have seen := seg.trans front
  rcases choice with stop | ⟨pc,room,i,hi,idx⟩
  · exact ⟨0,.here ⟨seen,base,stop,j,loop.bounded,count⟩⟩
  obtain ⟨work,emit⟩ := count.emitPath pc room hi idx fd handler hm seen base
  suffices ∃ len, Resume.PlanCost e sig (DirectoryTick slot w e sig b) (work+len) u c
      (DentsPacked w e sig b n l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨work+len,path⟩
  apply RunGuardCold.Cost.bindVariable emit
  rintro v d ⟨middle,next⟩
  exact DentsLoop.batchPath (j := j+1) (k := v) (a := d) next fd handler hm (seen.trans middle)
termination_by 56 - j
decreasing_by omega

private theorem DentsInput.directoryPath (fd : DentsInput w e slot h) (handler : KernelHandler w e sig)
    (pc : (view h).pc = 0x2043b0) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (DirectoryTick slot w e sig b) cost l h
      (DentsPacked w e sig b (fstatNumber h slot) l h) := by
  have start : Framed.Proof 51 (view h)
      (DentsLoop (view h).regs (view h).ram (fstatNumber h slot) 0) := by
    apply AvoidCert.atPc pc
    apply AvoidCert.bind (k := 11)
      (dentsLookup (view h).regs (view h).flags (view h).ram slot
        fd.entry.proc fd.entry.sp fd.entry.ret fd.entry.cap fd.small fd.valid fd.dir fd.space)
    exact fun _ found => found.start fd.valid
  have run := vFollowLeaf (B := DirectoryStep slot w e sig) (base := b) (k := l) handler
    fd.ctx.ready.toReady kc (fun hit => .inl hit) start
  suffices ∃ len, Resume.PlanCost e sig (DirectoryTick slot w e sig b) (51+len) l h
      (DentsPacked w e sig b (fstatNumber h slot) l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨51+len,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable run
  rintro k a ⟨_,seg,x,loop,mt⟩
  exact (loop.transfer mt).batchPath fd handler hm seg

end

section
variable {b h c : PlatformState} {i : Fin 16} {l k j : Nat}

private theorem DentsInput.sendDentsPath (fd : DentsInput w e i h) (handler : KernelHandler w e sig)
    (hm : restricted w h.cpu.external) (seg : SegEnd w e sig b l h k c) (bound : j ≤ 56)
    (buf : DentsCopy (view h).regs (view h).ram (fstatNumber h i) j (view c)) :
    ∃ cost, Resume.PlanCost e sig (DirectoryTick i w e sig b) cost k c (DentsEndF w e sig b l h) := by
  have ctx := fd.ctx.afterDents seg buf.base.frame
  obtain ⟨n,track⟩ := buf.trackS bound fd.entry.proc ctx
  have copy := vOutPlanS (B := DirectoryStep i w e sig) (base := b) (k := k) handler
    ctx.ready seg.kernel
    (filesRestricted seg ctx.ready.world hm) fd.entry.slot
    (fun hit => .inr (.inr hit)) track
  suffices ∃ len, Resume.PlanCost e sig (DirectoryTick i w e sig b) (n+1+len) k c
      (DentsEndF w e sig b l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨n+1+len,path⟩
  apply RunGuardCold.Cost.bindVariable copy
  rintro t d ⟨middle,y,res,mt⟩
  obtain ⟨len,path⟩ := (buf.copied res mt).endAtF handler (seg.trans middle) bound fd.valid
  exact ⟨len,path.map fun _ _ _ _ _ hit => ⟨.inr (.inl hit),dentsPaired ctx.ready.world hit⟩⟩

private theorem DentsPacked.finishPath (packed : DentsPacked w e sig b (fstatNumber h i) l h k c)
    (fd : DentsInput w e i h) (handler : KernelHandler w e sig) (hm : restricted w h.cpu.external) :
    ∃ cost, Resume.PlanCost e sig (DirectoryTick i w e sig b) cost k c (DentsEndF w e sig b l h) := by
  obtain ⟨seg,base,pc,count,bound,cur⟩ := packed
  have first := vFollowLeaf (B := DirectoryStep i w e sig) (base := b) (k := k) handler
    seg.ready seg.kernel (fun hit => .inl hit) (cur.copy base pc)
  suffices ∃ len, Resume.PlanCost e sig (DirectoryTick i w e sig b) (7+len) k c
      (DentsEndF w e sig b l h) by
    obtain ⟨len,path⟩ := this
    exact ⟨7+len,path⟩
  apply RunGuardCold.Cost.bindVariable first
  rintro t a ⟨_,front,x,buf,mt⟩
  exact fd.sendDentsPath handler hm (seg.trans front) bound (buf.transfer mt)

theorem dentsBodyPath {n : Nat} {ip : Addr} {a : PlatformState} {x y : View}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 11 0x200cae x)
    (mt : Matches x (view h)) (ae : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (DirectoryTick i w e sig b) cost l h
      (DentsEndF w e sig b l h) := by
  have pc : (view h).pc = 0x2043b0 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  rcases dentsSplit pc ae with ⟨cost,r,pos,nb,proof⟩ | ⟨small,slot,dir,space⟩
  · have path := dentsEarlyF (b := b) (l := l) handler rd kc nb proof
    exact ⟨cost,pos,path.map fun _ _ _ _ _ hit => directoryOrdinary rd.world hit⟩
  have ctx := resolveInputs src call pre ent hist fresh hd mt ae (.zero _ _) (.refl _) rd
  have fd : DentsInput w e i h := ⟨ctx.context,ae,small,slot,dir,space⟩
  obtain ⟨cost,pos,path⟩ := fd.directoryPath (b := b) (l := l) handler pc kc hm
  obtain ⟨len,run⟩ := RunGuardCold.Cost.bindVariable path (S := DentsEndF w e sig b l h)
    fun packed => packed.finishPath fd handler hm
  exact ⟨cost+len,by omega,run⟩

end

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
