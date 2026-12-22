import Kernel.Proofs.FxStateUserInstrOut
import Kernel.Proofs.UserInstrMemory

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
set_option backward.isDefEq.lazyWhnfCore false

variable {i : Fin 16} {s t : BusCpu}

theorem success_exit (e : MemEffect) (keep : Bool) (h : FullReady s)
    (mode : s.IA32_EFER.LMA = 1) (safe : SafeFlags s.RFLAGS t.RFLAGS) (mx : KeepsMX s t)
    (confined : UserAccess.Confined i e.stores) (next : Canonical t.Next_IP) :
    FullExit i s (.ok ()) (effect e s t keep false) := by
  have code := h.ready.codeOK 0
  have no : s.CPL ≠ 0 := by rw [h.ready.user]; decide
  exact ⟨⟨.ok (effect_post e keep false h safe confined)
    (in64BitMode_of_flatCode64 h.ready.flat mode) (fun eq => (no eq).elim)
    (fun _ => ⟨rfl,code.flat,code.stack,code.code,code.data⟩) (effect_controls e s t keep false),
    fun _ _ => ⟨h.ready.code.code,h.ready.code.data⟩⟩,fun _ =>
      ⟨rfl,h.ready.active,rfl,rfl,h.segments.transfer rfl rfl rfl rfl,fun _ =>
        ⟨h.fields.ss,h.fields.stack,h.fields.descriptor,h.fields.high,safe.iopl.trans h.fields.iopl,
          safe.vm.trans h.fields.vm,h.fields.sti,h.fields.concurrent⟩,
        fun eq => (no eq).elim,effect_debug e keep false mx⟩,fun _ _ => .straight rfl next⟩

variable [inst : Bindings] {ip : Addr} {c : Instruction_Context} {esc keep : Bool}
  {n j : Nat} {x : BitVec 8}

theorem success_replay (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (t : BusCpu) (e : MemEffect) (safe : SafeFlags s.RFLAGS t.RFLAGS) (mx : KeepsMX s t)
    (confined : UserAccess.Confined i e.stores) (next : Canonical t.Next_IP)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some (.ok (),assign (e.apply z) t)) : PathReplay i s := by
  have execute (z : BusCpu) (v : Prefix.Variant i s z) :
      Fetch_And_Execute.run z = some (.ok (),effect e z t keep false) := by
    rw [op.ok v (run z v),finish_eq]
    rfl
  refine ⟨_,_,execute s (.self i s),
    (success_exit e keep d.ready d.mode.lma safe mx confined next).path,?_⟩
  intro st m es agree _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,agree,rfl⟩
  exact ⟨_,execute _ v,effect_pair e keep false confined s t st m es,
    (success_exit e keep (d.ready.variant v) d.mode.lma safe mx confined next).path⟩

end Kernel.Proofs.Direct.UserInstr.Fx
