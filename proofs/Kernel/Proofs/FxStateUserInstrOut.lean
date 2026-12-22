import Kernel.Proofs.FxStateUserInstrEffect
import Kernel.Proofs.FxStateUserInstrForm
import Kernel.Proofs.UserInstrLive

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 260000
set_option pp.structureInstances false
set_option backward.isDefEq.lazyWhnfCore false

variable {i : Fin 16} {s z t : BusCpu} {a : Addr} {k : Nat}

theorem Preserves.paired (p : Preserves (withNextIP (afterFetches s k) a) t)
    (v : Prefix.Variant i s z) : overlay t z = assign z t := by
  obtain ⟨st,m,es,_,rfl⟩ := v
  exact congrArg (fun y => overlay y (perturb s st m es)) p.regs.symm

def noData (t : BusCpu) : MemEffect := ⟨t.oracle,[],[]⟩

theorem noData_confined (i : Fin 16) (t : BusCpu) :
    UserAccess.Confined i (noData t).stores := by
  intro _ h
  contradiction

variable [inst : Bindings] {ip : Addr} {c : Instruction_Context} {esc keep : Bool}
  {n j : Nat} {x : BitVec 8}

theorem enabled (d : DecoderState inst i s) (k : Nat) : Enabled (afterFetches s k) :=
  ⟨d.hardware.machine.cr0,d.hardware.machine.cr4,d.hardware.flat,d.hardware.machine.lma⟩

theorem Sets.replay {m : Action Unit} {target : Addr}
    (sets : Sets target m) (op : Opcode i s esc c ip x n j keep)
    (d : DecoderState inst i s) (next : Canonical target) (k : Nat)
    (decode : ∀ z, Prefix.Variant i s z →
      (decoder esc ip c).run (afterFetches z n) = some (m.run (afterFetches z k))) :
    PathReplay i s := by
  obtain ⟨a,r,t,post,pc,run⟩ := sets _ (enabled d k)
  have actual (z : BusCpu) (v : Prefix.Variant i s z) :
      (decoder esc ip c).run (afterFetches z n) = some (r,overlay t z) := by
    rw [decode z v]
    obtain ⟨st,b,es,_,rfl⟩ := v
    exact congrArg some (run (perturb s st b es))
  cases post with
  | @done x t p =>
    have eq : t.Next_IP = target := p.next.trans (pc x rfl)
    refine Fx.replay op d.ready d.mode t p.flags (eq.symm ▸ next) p.mxcsr ?_
    intro z v
    rw [actual z v,p.paired v]
  | @failed err t cause p =>
    refine fault_replay op d.ready t (noData t) false p.flags p.mxcsr
      (noData_confined i t) cause ?_
    intro z v
    rw [actual z v,p.paired v]
    rfl
  | @simd t p =>
    refine fault_replay (err := xm) op d.ready t (noData t) true p.flags p.mxcsr
      (noData_confined i t) (.trap ⟨XM_Exception,0,0⟩ (by decide)) ?_
    intro z v
    rw [actual z v]
    change some ((Except.error xm : Result Unit),cleared (overlay t z)) = _
    rw [p.paired v]
    rfl

end Kernel.Proofs.Direct.UserInstr.Fx
