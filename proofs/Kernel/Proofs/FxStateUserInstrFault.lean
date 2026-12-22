import Kernel.Proofs.FxStateUserInstrWait

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 210000

variable {i : Fin 16} {s : BusCpu} {ip : Addr} {c : Instruction_Context}
  {n j : Nat} {keep : Bool}

theorem mf_exit (h : FullReady s) (j : Nat) :
    PathExit i s (.error mf) (afterFetches s j) := by
  have r := h.ready
  refine ⟨⟨.fault ⟨MF_Exception,0,0⟩ (by decide) (fun eq => ?_) r.active r.stack r.descriptor
    (r.post j) r.user (r.codeOK j) r.concurrent ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩,
    fun _ _ => ⟨r.code.code,r.code.data⟩⟩,fun eq => by contradiction,
    fun _ => (h.after j).retained⟩
  exact False.elim ((by decide : MF_Exception ≠ 1) eq)

variable [inst : Bindings]

theorem mf_replay (op : Opcode i s false c ip 0x9b n j keep)
    (h : FullReady s) (mode : Prefix.Mode s) (env : Walk.PlatformControls inst)
    (cr : s.CR0 = 0x80010033) (lock : c.lock_prefix_present = false)
    (es : fswES s.FP87_Status ≠ 0) : PathReplay i s := by
  have execute (z : BusCpu) (v : Prefix.Variant i s z) :
      Fetch_And_Execute.run z = some (.error mf,afterFetches z j) := by
    apply op.error v
    rw [wait_decode op mode env cr v,lock,ite_eq_right es]
    rfl
  refine ⟨_,_,execute s (.self i s),mf_exit h j,?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,execute _ v,⟨rfl,rfl,rfl,rfl,fun _ same => same⟩,mf_exit (h.variant v) j⟩

end Kernel.Proofs.Direct.UserInstr.Fx
