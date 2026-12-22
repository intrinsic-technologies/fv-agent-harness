import Kernel.Proofs.ProcessSwitchImageFdBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch.Fd
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Leaf)
open SlotModel.SysTransition (IssuedCall costCarry)
open SlotModel.FsRecovery.Close (UsedAt)
open SlotModel.FsRun.FamilyFiles.FstatVisit (entryPlanKeep)
open SlotModel.VisitDescriptor (routedDesc)
open RunGuardCold.Fresh
open RunGuardCold.Fresh.DescriptorPhysical (BodyTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.structureInstances false

def VisitTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) : Check := fun t x y obs =>
  StatTick w e sig b i t x y obs ∨
    ∃ (l : Nat) (U : Fin 4 → Prop), CoveredPrefix e sig b l ∧
      (∀ p, UsedAt (traceWith e sig b l).cpu.external p → U p) ∧
      Span e sig (BodyTick U w e sig b) l (traceWith e sig b l) t x ∧
      BodyTick U w e sig b t x y obs

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h a c : PlatformState} {j l n t : Nat} {i : Fin 16} {ip : Addr} {o : StepObs}
  {U : Fin 4 → Prop} {R : Resume.Post}

theorem VisitTick.priv (hw : valid w) (hit : VisitTick w e sig b i t a c o) :
    a.cpu.CPL = 0 := by
  rcases hit with hit | ⟨_,_,_,_,_,body | reply⟩
  · exact StatTick.priv hw hit
  · exact (body.1.wide.lite hw).2.2.2.priv
  exact (Leaf.checked (b := b) hw reply).2.priv

theorem preservePrefix (actual : traceWith e sig b l = h) (cov : CoveredPrefix e sig b l)
    (used : ∀ p, UsedAt h.cpu.external p → U p)
    (plan : Resume.PlanCost e sig (BodyTick U w e sig b) n l h R) :
    Resume.PlanCost e sig (VisitTick w e sig b i) n l h R := by
  subst h
  let H := Span e sig (BodyTick U w e sig b) l (traceWith e sig b l)
  have carried := costCarry (H := H) (X := fun t x _ _ => H t x) plan (.zero _ _)
    (fun edge hit span => ⟨span,span.snoc edge hit⟩)
  exact (carried.map (Q := VisitTick w e sig b i)
    fun _ _ _ _ _ s => .inr ⟨l,U,cov,used,s.2,s.1⟩).weaken fun out => out.1

theorem pipe (original : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 27) :
    Plan w e sig b j i (VisitTick w e sig b i) := by
  have entry := handlerEntry original
  have src := entry.src
  have hw : valid w := entry.here.boot.1
  have he := call.env
  obtain ⟨_,plan1⟩ := entryPlanKeep (cost := 183) entry call fun o => routedDesc o (.inl nr)
  have front := plan1.history.map (Q := VisitTick w e sig b i) fun _ _ _ _ _ s => .inl (.inl s.2)
  refine (RunGuardCold.Cost.bindVariable (S := Stop w e sig b j i) front ?_).elim
    fun _ total => ⟨_,total⟩
  rintro l h ⟨span1,lo,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,x,y,fresh,hd0,mt⟩
  have traced := span1.traced (b₀ := b) rfl entry.here.covered
  have hd : SlotModel.SysTransition.Handler y 27 0x200cae x := by
    rw [nr] at hd0
    exact hd0
  have frAH : Frame (fun q => Inputs q ∧ SlotModel.SysTransition.OutsideCall i q)
      a.cpu.external h.cpu.external := toEntry fresh hd mt
  have steps : Span e sig (SlotModel.KernelChecked w e sig) k a l h :=
    hist.map fun _ _ _ _ _ s => s.1.kernel
  have res0 := src.resources
  have start := BootLayout.resourceIssued res0.io res0.dma call
  have midR := BootLayout.resourcePidSpan hw start.1 start.2 pre
  obtain ⟨ioH,dmaH⟩ := SlotModel.Schedule.resourceKernel hw midR.1 midR.2 steps
  have bootAH : Frame BootPT.area a.cpu.external h.cpu.external :=
    frAH.mono fun q hq => ⟨Direct.Inputs.tables hq,by
      have rg := hq
      unfold BootPT.area at rg
      unfold SlotModel.SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega⟩
  have sp : x.regs[4] = 0x123ff18 := (hd.keep 4 (by decide) (by decide)).trans fresh.spAt
  have ctx : Pipe2Ctx w e i a h x := by
    refine ⟨hw,he,rd,kc,ioH,dmaH,ent.selected.image,bootAH,?_,
      hm,mt,hd.pc,sp,?_,
      (hd.keep 7 (by decide) (by decide)).trans fresh.proc⟩
    · intro zero v act
      rw [kp.root,ent.selected.root,Kernel.Proofs.Direct.Schedule.active_slot] at act
      rw [← Option.some.inj act]
      exact zero
    · have wd := hd.word
      rw [sp] at wd
      exact wd
  have tabA : Frame FsRun.TableBytes a.cpu.external h.cpu.external :=
    frAH.mono fun _ hp => ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
      Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  have pipeJ (r : Nat) (small : r < 4) :
      ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) =
        ramReadU32 (traceWith e sig b j).cpu.external (Transport.pipeAddr FsRun.lm r) := by
    have area := FsRun.TableBytes.pipe ⟨r,by omega⟩
    exact LoaderSpan.word32 ent.frame _
      (fun t ht => FsRun.Records.input (FsRun.TableBytes.records (area.byte t (by omega))))
  have hU : ∀ r, Pipe2Used e sig b j r → SlotModel.FsRecovery.Close.UsedAt a.cpu.external r := by
    intro r hr
    unfold SlotModel.FsRecovery.Close.UsedAt
    rw [pipeJ r.val r.isLt]
    exact hr
  have hU' : ∀ r (small : r < 4), ramReadU32 a.cpu.external (Transport.pipeAddr FsRun.lm r) = 1 →
      Pipe2Used e sig b j ⟨r,small⟩ := by
    intro r small hr
    unfold Pipe2Used SlotModel.FsRecovery.Close.UsedAt
    rw [← pipeJ r small]
    exact hr
  have rtA : FsRun.RuntimeTables w a.cpu.external :=
    src.resources.tables.frame (ent.frame.mono fun _ hp => FsRun.Records.input hp)
  have rth : FsRun.RuntimeTables w h.cpu.external :=
    rtA.fields (frAH.mono fun _ hp =>
      ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
        Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose.tables_outside hp i⟩)
      fun p lo hi _ => rd.present p (FsRun.Records.input ⟨by omega,by omega⟩)
  have sameAH : FsRun.SameChannels a.cpu.external h.cpu.external := FsRun.TableBytes.channels tabA
  obtain ⟨mb,planb⟩ := Pipe.pipe2Body (U := Pipe2Used e sig b j) (b := b)
    (l := l) (sig := sig) ctx tabA hU
  have used : ∀ p, UsedAt h.cpu.external p → Pipe2Used e sig b j p := by
    intro p active
    have area := FsRun.TableBytes.pipe ⟨p.val,by omega⟩
    apply hU' p.val p.isLt
    rw [← LoaderSpan.word32 tabA (Transport.pipeAddr FsRun.lm p.val)
      (fun j hj => area.byte j (by omega))]
    exact active
  refine ⟨mb+14,preservePrefix traced.2.1 traced.1 used ?_⟩
  refine (planb.history.map (Q := BodyTick (Pipe2Used e sig b j) w e sig b)
    fun _ _ _ _ _ s => .inl s.1).bind ?_
  rintro t c ⟨body,mid,dW⟩
  have d := DescriptorPhysical.doneOrig dW
  have keepAC : Frame (FreshKeepW i) a.cpu.external c.cpu.external :=
    (frAH.mono fun _ hq => ⟨hq.1.1,hq.1.2.1⟩).trans (d.keep.mono fun _ hq => ⟨hq.1.1,by
      rcases hq.1.2.2 with low | drv | pt
      · exact .inl low
      · exact .inr (.inl drv)
      · exact .inr (.inr (.inl pt)),hq.2⟩)
  have tab : FsRun.SameChannels a.cpu.external c.cpu.external ∨
      SlotModel.FsRun.Pipe2.Made i a.cpu.external c.cpu.external := by
    rcases d.tab with same | made
    · exact .inl (sameAH.trans same)
    · exact .inr (made.back tabA)
  have path2 : Span e sig (Pipe2Tick (Pipe2Used e sig b j) w e sig b) k a t c :=
    (hist.map fun _ _ _ _ _ s => Or.inl (Or.inr (Or.inl s))).trans
      (body.map fun _ _ _ _ _ s => s.1.1)
  have chan := pipe2ChannelsAt src call pre ent path2 hU' keepAC rtA (d.files rth) tab
  have rp := finishAtW src call pre ent hist rd kp dk fresh hd mt (d.endAt mt) chan
    (pipe2FixedAt src call pre ent path2 hU' rtA (d.files rth) tab nr)
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  have ans := DescriptorPhysical.answerPhysF (cost := 1) he entry.here src chk call rp
    (by omega) (Pipe2Rax.notBlock d.rax)
  refine (ans.history.map (Q := BodyTick (Pipe2Used e sig b j) w e sig b)
    fun _ _ _ _ _ s => .inr s).weaken ?_
  rintro u z ⟨tail,_,⟨pick,res⟩,_,fr,_⟩
  refine stop original (pick.ready (by decide) res) (fun _ ne => FreshKeepW.held fr ne)
    (FreshKeepW.fx fr) ?_
  intro v ne
  have earlier := (regionSpan pre fun s => dispatch hw s.dispatch v).trans
    (regionSpan hist fun s => dispatch hw (.inr s.1.kernel) v)
  have middle := regionSpan (v := v) body fun s => s.2 v ne
  have reply := regionSpan tail fun s => dispatch hw (.inr s.1.1.kernel) v
  exact (earlier.trans middle).trans reply

end Kernel.Proofs.Direct.ProcessSwitch.Fd
