import Kernel.Proofs.ChildAlloc
import Kernel.Proofs.ChildAllocCerts
import Kernel.Proofs.ChildRowLocal
import Kernel.Proofs.VisitDescriptorPipe2PhysicalRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildAlloc
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRecovery.Close (UsedAt)
open SlotModel.VisitDescriptor
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b h a c : PlatformState} {l t : Nat} {U : Fin 4 → Prop} {o : StepObs}

def FullGuarded (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b h : PlatformState) : Check :=
  fun t a c o => Pipe2Physical.Pipe2Tick U w e sig b t a c o ∧
    ∀ p, Used h.cpu.external p → Frame (FullRow p) a.cpu.external c.cpu.external

def FullBodyTick (U : Fin 4 → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b h : PlatformState) : Check :=
  fun t a c o => FullGuarded U w e sig b h t a c o ∨
    NetRun.DenialVisit.Leaf SlotModel.FsRun.FamilyFiles.VisitStatPath.HistKeptF w e sig t a c o

theorem FullGuarded.guarded (hit : FullGuarded U w e sig b h t a c o) :
    Guarded U w e sig b h t a c o :=
  ⟨hit.1,fun p hp => (hit.2 p hp).mono fun _ hx => FullRow.body hx⟩

theorem FullBodyTick.frame (hit : FullBodyTick U w e sig b h t a c o)
    (p : Fin 16) (used : Used h.cpu.external p) :
    Frame (FullRow p) a.cpu.external c.cpu.external := by
  rcases hit with main | reply
  · exact main.2 p used
  exact reply.1.1.frame.mono fun q hq =>
    .inl (.inl (RunGuardCold.Fresh.kept_files q (.inr (FullRow.area hq))))

theorem FullBodyTick.word {s : TraceStates} {p : Fin 16}
    (hit : FullBodyTick U w e sig b h t (s t) (s (t+1)) o)
    (used : Used h.cpu.external p) (d : Nat) (hd : d + 4 ≤ 4120) :
    ChildRow.word s p (t+1) d = ChildRow.word s p t d := by
  have area : Inside (FullRow p) (ChildRow.base p) 4120 := by
    change Inside (FullRow p) (Transport.pipeAddr FsRun.lm p.val) 4120
    unfold Inside
    rw [FsRun.pipe_nat p.isLt]
    exact ⟨by omega,by omega,fun _ lo hi => ⟨lo,hi⟩⟩
  exact congrArg UInt32.toNat (LoaderSpan.word32 (hit.frame p used) _ (area.sub d 4 hd).byte)

theorem BodyTick.forget (hit : BodyTick U w e sig b h t a c o) :
    RunGuardCold.Fresh.DescriptorPhysical.BodyTick U w e sig b t a c o :=
  hit.imp_left fun body => body.1

theorem BodyTick.kernel (hit : BodyTick U w e sig b h t a c o) : a.cpu.CPL = 0 := by
  rcases hit.forget.phys with ⟨_,s⟩ | ⟨_,_,code,_⟩
  · exact s.1.1.kernel.priv.1
  · exact (SlotModel.SysTransition.CodeCheck.control code).1.priv.1

omit [Kernel.Proofs.NetworkConfig] in
theorem used_of_word {s : TraceStates} {p : Fin 16}
    (h : ChildRow.word s p l 0 = 1) : Used (s l).cpu.external p := by
  unfold ChildRow.word at h
  rw [show ChildRow.base p + BitVec.ofNat 64 0 = ChildRow.base p from BitVec.add_zero _] at h
  exact UInt32.toNat_inj.mp h

theorem rows {src : Prop} (cv : CoveredPrefix e sig b l)
    (span : Span e sig (BodyTick U w e sig b (traceWith e sig b l))
      l (traceWith e sig b l) t (traceWith e sig b t))
    (hit : BodyTick U w e sig b (traceWith e sig b l) t
      (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t)) :
    ChildRow.RowsAt src e sig b t := by
  rcases hit with ⟨_,keep⟩ | reply
  · have le := span.fold (fun i _ => l ≤ i) (Nat.le_refl l)
      (fun _ _ _ _ h _ _ => Nat.le.step h)
    refine ChildRow.RowsAt.atUsed le ?_ (fun p hp => keep p (used_of_word hp))
    intro u lo hi
    have prior := (span.traced rfl cv).2.2 u lo hi
    rw [prior.kernel]
    decide
  apply ChildRow.RowsAt.frame
  intro p
  refine reply.1.1.frame.mono ?_
  intro a ha
  have := p.isLt
  unfold ChildRow.Body Window at ha
  exact .inl (.inl (RunGuardCold.Fresh.kept_files a (.inr ⟨by omega,by omega⟩)))

end Kernel.Proofs.Direct.ChildAlloc
