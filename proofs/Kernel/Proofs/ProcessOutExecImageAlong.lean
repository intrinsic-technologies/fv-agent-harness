import Kernel.Proofs.ProcessOutExecReleaseAlong
import Kernel.Proofs.ProcessOutExecImage

namespace Kernel.Proofs.Direct.ProcessOutside.Exec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Registry.PC
open Direct.ProcessRun (entryAddr)
open Direct.FsRun (poolWords pool_size)
open SlotModel.FsRecovery.Close
open SlotModel.ProcessRun.Family
open Release.Live (area needed Needed)
open ProcessFiles (inodeInput poolOutside)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {x y : View} {s dest : Addr} {words : Nat} {U : Fin 4 → Prop}

def retained (m : Ram) (p : Addr) := ∃ u, Needed m u ∧ Release.Region u p

theorem retained.area {m : Ram} {p : Addr} (hp : retained m p) : Window 0x222ae0 0x206800 p := by
  obtain ⟨_,_,h⟩ := hp
  exact Release.Live.area h

def imageMemory (i : Fin 16) (x : View) : Ram :=
  sweepMemory (save3 (memStore x.ram 0x123fe98 0x201c26#64)
    0x123fe98 0x123ff10 x.regs[14] (entryAddr i)) true
    (0x123fe98-8-8-8) (0x123fe98-8) i 32

theorem sweepMemory_eq (call : SweepAt i x y) :
    output y true 0x123fe98 i = imageMemory i x := by
  unfold output imageMemory
  rw [call.ram,call.bp,call.r14,call.bx]

private theorem subset {E : Addr → Prop} (sub : ∀ q, E q → Window 0x222ae0 0x206800 q)
    (p : Addr) (h : Reap.ReleaseP U p ∨ E p) : Stack.kept p := by
  rcases h with (rel | pas) | extra
  · exact .inl (.inl (ReleaseP.kept rel))
  · exact .inl (.inr pas)
  · exact .inr (sub p extra)

private theorem liveSubset {Q : View → Prop} (p : Addr)
    (h : Release.Live.Kept (Reap.ReleaseP U) Q p) : Stack.kept p := by
  rcases h with (rel | pas) | ⟨u,_,extra⟩
  · exact .inl (.inl (ReleaseP.kept rel))
  · exact .inl (.inr pas)
  · exact .inr (area extra)

theorem liveSplit (sweep : Release.Live.ExecSweep) (put : Release.Live.Put) (sample : Sample)
    (v : Valid words x.ram) (hw : words ≤ 0x40000) (st : Room s 72)
    (low : dest.toNat < 2^30) (pc : x.pc = startPc true)
    (sp : x.regs[4] = s) (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (ret : memLoad x.ram s 64 = dest)
    (keep : ∀ q, U q → UsedAt (output x true s i) q) :
    let E := retained (output x true s i)
    Avoid.Bare (fun p => Reap.ReleaseAll p ∨ E p) 1 x
      (fun a => Avoid.OtherCert (fun p => Reap.ReleaseP U p ∨ E p) (afterExecPush x s i) a
        (Exit x true s dest i words) ∧
        ProcessRings.Release.OtherCode (Reap.ReleaseP U) (afterExecPush x s i) a
          (Exit x true s dest i words)) := by
  dsimp only
  apply ((Stack.enter pc arg sp st).mono
    (subset (U := fun _ => True) (E := retained (output x true s i)) fun _ hp => hp.area)).weaken
  intro a tail
  refine ⟨?_,Stack.tailRows v hw st low ret keep tail⟩
  have post : Release.Live.Cert (Reap.ReleaseP U) Avoid.OtherSite
      (afterExecPush x s i) a (Exit x true s dest i words) := by
    unfold afterExecPush
    have first : Release.Live.Cert (Reap.ReleaseP U) Avoid.OtherSite 6 a (Entered x true i s) :=
      fun _ _ => tail.mono liveSubset
    apply first.bind
    intro y h
    have good : Valid words y.ram := by rw [h.ram]; exact v.save st _ _ _
    have run := sweep (U := U) (words := words) good hw h.sp st.loop h.bp h.pc h.ptr h.idx
      (by rw [h.ram]; exact keep) 32 (by decide)
    rw [h.ram] at run
    exact run.bind fun _ step _ _ =>
      (Stack.Checked.SlotModel.FsRecovery.Close.finish st ret low h step).mono liveSubset
  apply (post put sample).mono
  rintro p (hp | ⟨u,live,hp⟩)
  · exact .inl hp
  exact .inr ⟨u,fun z hz => by rw [hz.ram]; exact live,hp⟩

variable [Kernel.Proofs.NetworkConfig]

theorem liveSweeps (sweep : Release.Live.ExecSweep) (put : Release.Live.Put) :
    Sweeps w e sig i x (Frame (retained (imageMemory i x))) := by
  intro k b y call tables handler h seg mt
  let pipes := UsedAt (output y true 0x123fe98 i)
  let sample : Sample := ⟨b.cpu.oracle,0⟩
  have split := liveSplit (U := pipes) (dest := 0x201c26) sweep put sample
    (runtime_valid (call.tables tables)) (Nat.le_of_lt pool_size.2.2)
    execSweepRoom (by decide) call.pc call.sp call.arg
    (by rw [call.ram]; exact word64_at _ _ _) (fun _ u => u)
  have run := followSplit (k := k) (U := pipes) (E := retained (output y true 0x123fe98 i))
    (fun _ hp => inodeInput hp.area) call handler h seg mt split
  apply run.map
  intro _ _ _ _ _ tick
  refine ⟨tick.1,?_⟩
  rw [← sweepMemory_eq call]
  exact tick.2

theorem imageAlong (sweep : Release.Live.ExecSweep) (put : Release.Live.Put) : ImageAlong := by
  intro w e sig b k i ip j a n cut other src ordinary
  have run := imageRouteBy (R := Frame (retained (imageMemory i (view a))))
    (fun fr => fr.mono fun _ hp => hp.area) (liveSweeps sweep put) cut other src ordinary
  apply (run.history.map (Q := ExecImageTickS i w e sig) (fun _ _ _ _ _ tick => tick.1)).weaken
  rintro l c ⟨path,_,visit,call⟩
  refine ⟨visit,call,?_⟩
  intro u live t lo hi
  obtain ⟨_,actual,ticks⟩ := path.traced cut.state cut.covered
  rw [actual] at live
  obtain ⟨y,z,r,first,out,last,mt⟩ := call.route
  have needR : Needed r.ram u :=
    needed (mt.mem.mono fun _ hp => inodeInput (area hp)) (liveNeeded live)
  have needZ : Needed z.ram u := by
    rw [last.ram] at needR
    refine needed ((execCallFrame _ _).mono ?_) needR
    intro p hp
    have h := area hp
    unfold Window at h
    unfold Direct.FsRun.Records
    omega
  have final : Needed (imageMemory i (view a)) u := by
    rw [← sweepMemory_eq first,← out.ram]
    exact needZ
  have hit := ticks t lo hi
  rintro p (slot | pool)
  · exact hit.2 p ⟨u,final,slot⟩
  · exact SlotModel.ClockRow.checkedOutside (ExecImageTick.logged hit.1.old).kernel p
      (poolOutside cut.selected.ready.world pool)

end Kernel.Proofs.Direct.ProcessOutside.Exec
