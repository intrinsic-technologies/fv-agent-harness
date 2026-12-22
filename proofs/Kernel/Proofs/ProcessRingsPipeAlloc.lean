import Kernel.Proofs.ProcessRingsUsed
import Kernel.Proofs.VisitDescriptorPipe2PhysicalRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FsRecovery.Close (UsedAt)
open SlotModel.SysTransition
open Kernel.Proofs.Direct.NetRun.DenialVisit (rowFileBytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option autoImplicit false

def PipeAllocRows : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {l t : Nat} {U : Fin 4 → Prop},
    valid w → CoveredPrefix e sig b l →
    (∀ r, UsedAt (traceWith e sig b l).cpu.external r → U r) →
    Span e sig (BodyTick U w e sig b) l (traceWith e sig b l) t (traceWith e sig b t) →
    BodyTick U w e sig b t (traceWith e sig b t) (traceWith e sig b (t+1)) (obsWith e sig b t) →
    RowsAt e sig b t

theorem pipeAllocRows : PipeAllocRows := by
  intro w e sig b l t U hw cv used span tick
  rcases tick with body | reply
  · rcases body.2 with ⟨P,_,release,leaf⟩ | tame
    · have le := span.fold (fun i _ => l ≤ i) (Nat.le_refl l)
        (fun _ _ _ _ h _ _ => Nat.le.step h)
      refine RowsAt.ofPipe2 (l := l) leaf.1.1 le ?_ ?_
      · intro u lo hi
        have prior := (span.traced rfl cv).2.2 u lo hi
        rcases prior.phys with ⟨_,s⟩ | ⟨_,_,code,_⟩
        · rw [s.1.1.kernel.priv.1]
          decide
        · rw [(CodeCheck.control code).1.priv.1]
          decide
      · intro r active q row
        exact .inl (release q (.inr ⟨r,used r active,.inr row⟩))
    · obtain ⟨_,_,code,_⟩ := tame.down
      exact PipeEffects.trapRows hw (CodeCheck.control code).1
        (fun q v mem hp => (CodeCheck.check code).1.1.1.1 q v mem (.inl hp))
  · exact RowsAt.ofLogged reply.1.1 fun q row => .inl (.inl (kept_files q (rowFileBytes row)))

omit [Kernel.Proofs.NetworkConfig] in
theorem pipeAllocUsed {a h : Ram} {U : Fin 4 → Prop} (tab : Frame FsRun.TableBytes a h)
    (src : ∀ r (small : r < 4), ramReadU32 a (Transport.pipeAddr FsRun.lm r) = 1 →
      U ⟨r,small⟩) : ∀ r, UsedAt h r → U r := by
  intro r active
  have area := FsRun.TableBytes.pipe ⟨r.val,by omega⟩
  apply src r.val r.isLt
  rw [← LoaderSpan.word32 tab (Transport.pipeAddr FsRun.lm r.val)
    (fun j hj => area.byte j (by omega))]
  exact active

end Kernel.Proofs.Direct.RunGuardCold.Fresh.DescriptorPhysical
