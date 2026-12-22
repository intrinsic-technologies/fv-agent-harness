import Kernel.Proofs.ProcessPipeUnselectedContract
import Kernel.Proofs.ProcessPipeCallArgs
import Kernel.Proofs.ProcessPipeCallProject
import Kernel.Proofs.ProcessPipeCallWriteFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.Direct.SlotModel Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c start : PlatformState} {o : StepObs} {t u : Nat} {sp ret : Addr}
  {i q : Fin 16} {p : Rings.Pipe} {J : Addr → UInt8 → Prop}

theorem scalarSameCount {s : TraceStates} (hw : valid w)
    (h : ReadCheck (i ≠ 0) PhysKeep J w e sig t (s t) (s (t+1)) o) :
    Rings.count s (t+1) p = Rings.count s t p := by
  have fr := trap_keep h.1.1.1 hw (fun _ _ mem hp => h.1.2.1.1.1 _ _ mem hp.phys)
  exact (quiet_of_rows (s := s) (t := t) (p := p)
    (fr.mono fun _ hp => BootRows.park hp)).cnt

theorem scalarQuiet (hw : valid w)
    (h : ReadCheck (i ≠ 0) PhysKeep (handlerStores w i false) w e sig t a c o) :
    ScalarEdge w e sig start i false t a c o := by
  refine ⟨?_,?_⟩
  · obtain ⟨⟨ctrl,⟨⟨avoid,mx⟩,reads⟩,rx⟩,skip⟩ := h
    exact ⟨⟨ctrl,⟨⟨fun _ _ hit hp => avoid _ _ hit hp.1,mx⟩,reads⟩,rx⟩,skip⟩
  rintro s rfl rfl p ne
  exact (ne (scalarSameCount (s := s) (t := t) (p := p) hw h)).elim

theorem scalarWriteStep (hw : valid w)
    (h : WriteVisit (i ≠ 0) w e sig (view start) i sp ret t a c o) :
    ScalarEdge w e sig start i true t a c o := by
  refine ⟨writeCheck h,?_⟩
  rintro s rfl rfl p ne
  exact writeSelected (WriteVisit.changed (s := s) (p := p) hw h ne).1

theorem scalarEmptyStep (hw : valid w) (empty : readSize (view start) i q = 0)
    (h : EmptyReadCheck (i ≠ 0) w e sig start i q t a c o) :
    ScalarEdge w e sig start i false t a c o := by
  refine ⟨emptyCheck h,?_⟩
  rintro s rfl rfl p ne
  have fr := trap_keep h.1.1.1 hw (fun _ _ mem hp =>
    h.1.2.1.1.1 _ _ mem ⟨hp.phys,fun pos => by omega⟩)
  exact (ne (quiet_of_rows (s := s) (t := t) (p := p)
    (fr.mono fun _ hp => BootRows.park hp)).cnt).elim

omit [Kernel.Proofs.NetworkConfig] in
private theorem readRow {s : TraceStates}
    (fr : Frame (ReadSaved q) (s t).cpu.external (s (t+1)).cpu.external)
    (ne : Rings.count s (t+1) p ≠ Rings.count s t p) : (row p).val = q.val := by
  apply Classical.byContradiction
  intro diff
  apply ne
  apply countOutside (s := s) (t := t) (q := p) (a := PrepCopy.Pipe.headAddr q)
    (n := 8) (fr.mono fun _ hp => .inr hp)
  have head := PrepCopy.Pipe.head_nat q
  have cnt := PrepCopy.Pipe.count_nat (row p)
  omega

theorem scalarDataStep {idx : Fin 128} (hw : valid w)
    (used : SysRead.Used i (view start) idx) (kind : SysRead.tag start.cpu.external idx = 3)
    (obj : (SysRead.object start.cpu.external idx).toNat = q.val)
    (h : DataReadCheck (i ≠ 0) w e sig b u start i q sp ret t a c o) :
    ScalarEdge w e sig start i false t a c o := by
  refine ⟨dataCheck h,?_⟩
  rintro s rfl rfl p ne
  rcases h with full | ⟨_,_,_,_,_,_,_,_,_,_,fr⟩
  · exact (ne (scalarSameCount (s := s) (t := t) (p := p) hw full)).elim
  exact (readSelected (v := view start) (p := p) (i := i)).mpr
    ⟨idx,used,kind,obj.trans (readRow (s := s) (t := t) (p := p) fr ne).symm⟩

end Kernel.Proofs.Direct.ProcessPipeCall
