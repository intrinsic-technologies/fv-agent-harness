import Kernel.Proofs.FsRunRecords
import Kernel.Proofs.SysTransitionQueued

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
open X86 Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF procTF_nat stackTF)
open Kernel.Proofs.Direct.ProcessRun (field fieldAddr field_load role_inside RoleBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {s : TraceStates} {j k n : Nat} {i : Fin 16} {ip r : Addr}
  {a b c d : PlatformState} {x y z : View} {m t : Ram} {p : Addr}

theorem TableBytes.away (h : TableBytes p) (i : Fin 16) :
    p.toNat < 0x20d210 + 912*i.val ∨ 0x20d210 + 912*i.val + 776 ≤ p.toNat := by
  rcases h with (h|h) | ⟨u,h⟩ | ⟨j,h⟩ | ⟨q,h⟩
  · unfold Window at h; omega
  · omega
  · unfold Window at h
    by_cases eq : u.val = i.val <;> omega
  · unfold Window at h; omega
  · unfold Window at h; omega

theorem TableBytes.call (h : TableBytes p) (i : Fin 16) : OutsideCall i p := by
  have := h.away i
  have := h.records.2
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem TableBytes.restore (h : TableBytes p) (i : Fin 16) :
    SlotModel.Schedule.OutsideRestore i p := by
  have := h.away i
  have := h.records.2
  unfold SlotModel.Schedule.OutsideRestore OutsideTF Window stackTF
  rw [SlotModel.Schedule.mode_nat]
  simp only [BitVec.reduceToNat]
  omega

theorem RuntimeTables.of_present (inv : RuntimeTables w m) (fr : Frame TableBytes m t)
    (pr : Present t) : RuntimeTables w t := by
  refine inv.fields fr ?_
  intro a lo hi _
  exact pr a (Records.input ⟨by omega,by omega⟩)

variable [Kernel.Proofs.NetworkConfig]

theorem TableBytes.queued (q : Queued w e s j i r d) :
    Frame TableBytes (s j).cpu.external d.cpu.external :=
  q.frame.mono fun _ hp => ⟨hp.records.input,hp.call i⟩

theorem RuntimeTables.queued (inv : RuntimeTables w (s j).cpu.external)
    (q : Queued w e s j i r d) :
    RuntimeTables w d.cpu.external ∧ SameChannels (s j).cpu.external d.cpu.external :=
  ⟨inv.of_present (TableBytes.queued q) q.selected.ready.present,
    TableBytes.channels (TableBytes.queued q)⟩

theorem TableBytes.resumed (hw : valid w) (h : FastResult w b i r x c) :
    Frame TableBytes x.ram c.cpu.external := by
  obtain ⟨_,copy,fr⟩ := h.copied hw
  exact (copy.frame.mono (Q := TableBytes) fun _ hp => hp.restore i).trans
    (fr.mono fun _ hp => hp.records.input)

theorem RuntimeTables.resumed (inv : RuntimeTables w x.ram) (hw : valid w)
    (h : FastResult w b i r x c) :
    RuntimeTables w c.cpu.external ∧ SameChannels x.ram c.cpu.external := by
  have fr := TableBytes.resumed hw h
  obtain ⟨_,_,_,_,out⟩ := h.last
  exact ⟨inv.of_present fr out.present,TableBytes.channels fr⟩

end Kernel.Proofs.Direct.FsRun
