import Kernel.Proofs.RunNmiSegment

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def invalidate (s : BusCpu) : BusCpu :=
  {s with DS := filtered s.DS, ES := filtered s.ES, FS := based s.FS, GS := based s.GS}

def rawInvalidate (s : BusCpu) : BusCpu :=
  {s with DS := filtered s.DS, ES := filtered s.ES, FS := filtered s.FS, GS := filtered s.GS}

variable {s : BusCpu} {seg : Segment}

theorem kept (e : filtered seg = seg) (v : seg.descriptor_valid = some true) :
    based seg = filtered seg := by
  rw [based,e,v,ite_eq_right (by decide)]

theorem replaced (e : filtered seg = nullStack seg) :
    Set_Segment_Base (oldBase seg) (filtered seg) = .ok (based seg) := by
  rw [based,e,ite_eq_left (show (nullStack seg).descriptor_valid = some false from rfl)]
  exact putBase _ _

private theorem valid_read (t : BusCpu) {v : Bool} (h : seg.descriptor_valid = some v) :
    (Runtime.readInitialized seg.descriptor_valid : Walk.Action Bool).run t = (.ok v,t) := by
  rw [h]
  rfl

private def last (base : Addr) : Walk.Action Unit := do
  if not (← Runtime.readInitialized (← get).GS.descriptor_valid) then
    GS.assign (← Set_Segment_Base base (← get).GS)

private theorem last_run (t : BusCpu) (g : ValidData seg) :
    (last (oldBase seg)).run {t with GS := filtered seg} = (.ok (),{t with GS := based seg}) := by
  let u := {t with GS := filtered seg}
  unfold last
  spec_bind_with (get_run u)
  rcases g.result.2 with ⟨e,v⟩ | e
  · spec_bind_with (valid_read u (show (filtered seg).descriptor_valid = some true by rw [e,v]))
    rw [kept e v]
    rfl
  · spec_bind_with (valid_read u (show (filtered seg).descriptor_valid = some false by rw [e]; rfl))
    spec_bind_with (get_run u)
    spec_bind_with (liftM_run_of_ok (replaced e) u)
    rfl

theorem invalidate_run (h : Segments s) (flat : FlatCode64 s.CS) (lma : s.IA32_EFER.LMA = 1) :
    (Invalidate_Inaccessible_Data_Segments 3).run s = (.ok (),invalidate s) := by
  let d := {s with DS := filtered s.DS}
  let e := {d with ES := filtered s.ES}
  let f := {e with FS := filtered s.FS}
  let t := rawInvalidate s
  let u := {e with FS := based s.FS}
  have mode : In64BitMode t := in64BitMode_of_flatCode64 flat lma
  unfold Invalidate_Inaccessible_Data_Segments
  spec_bind_with (get_run s)
  spec_bind_with (liftM_run_of_ok (readBase h.fsBase) s)
  spec_bind_with (get_run s)
  spec_bind_with (liftM_run_of_ok (readBase h.gsBase) s)
  spec_bind_with (get_run s)
  spec_bind_with (liftM_run_of_ok h.ds.result.1 s)
  spec_bind_rfl
  spec_bind_with (get_run d)
  spec_bind_with (liftM_run_of_ok h.es.result.1 d)
  spec_bind_rfl
  spec_bind_with (get_run e)
  spec_bind_with (liftM_run_of_ok h.fs.result.1 e)
  spec_bind_rfl
  spec_bind_with (get_run f)
  spec_bind_with (liftM_run_of_ok h.gs.result.1 f)
  spec_bind_rfl
  spec_bind_with mode
  spec_bind_with (get_run t)
  rcases h.fs.result.2 with ⟨he,v⟩|he
  · spec_bind_with (valid_read t (show (filtered s.FS).descriptor_valid = some true by rw [he,v]))
    unfold invalidate
    rw [kept he v]
    exact last_run f h.gs
  · spec_bind_with (valid_read t (show (filtered s.FS).descriptor_valid = some false by rw [he]; rfl))
    spec_bind_with (get_run t)
    spec_bind_with (liftM_run_of_ok (replaced he) t)
    spec_bind_rfl
    exact last_run u h.gs

theorem Segments.invalidate (h : Segments s) : Segments (RunNmi.invalidate s) :=
  ⟨h.ds.filtered,h.es.filtered,h.fs.based,h.gs.based,
    ⟨_,(base_eq h.fs h.fsBase).trans (readBase h.fsBase)⟩,
    ⟨_,(base_eq h.gs h.gsBase).trans (readBase h.gsBase)⟩⟩

end Kernel.Proofs.Direct.RunNmi
