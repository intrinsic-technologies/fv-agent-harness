import Kernel.Proofs.FxStateUserInstrVector
import Kernel.Proofs.FxStateUserInstrSuccess

namespace Kernel.Proofs.Direct.UserInstr.Fx
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore false

variable {i : Fin 16} {s z t : BusCpu} {a : Addr}

theorem Preserves.pairedEffect (p : Preserves (withNextIP s a) t)
    (v : Prefix.Variant i s z) (e : MemEffect) : overlay t (e.apply z) = assign (e.apply z) t := by
  obtain ⟨st,b,es,_,rfl⟩ := v
  exact congrArg (fun y => overlay y (e.apply (perturb s st b es))) p.regs.symm

variable [inst : Bindings] {ip : Addr} {c : Instruction_Context} {esc keep : Bool}
  {n j : Nat} {x : BitVec 8} {m : Action Unit}

theorem RegExit.afterRead {r : Result Unit} (post : RegExit (withNextIP s a) r t)
    (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s) (e : MemEffect)
    (confined : UserAccess.Confined i e.stores) (next : r = .ok () → Canonical a)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some (r,overlay t (e.apply z))) : PathReplay i s := by
  cases post with
  | @done value t p =>
    have pc : Canonical t.Next_IP := by rw [p.next]; exact next rfl
    refine success_replay op d t e p.flags p.mxcsr confined pc ?_
    intro z v
    rw [run z v,p.pairedEffect v e]
  | @failed err t cause p =>
    refine fault_replay op d.ready t e false p.flags p.mxcsr confined cause ?_
    intro z v
    rw [run z v,p.pairedEffect v e]
    rfl
  | @simd t p =>
    refine fault_replay (err := xm) op d.ready t e true p.flags p.mxcsr confined
      (.trap ⟨XM_Exception,0,0⟩ (by decide)) ?_
    intro z v
    rw [run z v]
    change some ((Except.error xm : Result Unit),cleared (overlay t (e.apply z))) = _
    rw [p.pairedEffect v e]
    rfl

theorem Uniform.afterRead (body : Uniform m)
    (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (u : BusCpu) (e : MemEffect) (safe : SafeFlags s.RFLAGS u.RFLAGS) (mx : KeepsMX s u)
    (confined : UserAccess.Confined i e.stores) (next : Canonical u.Next_IP)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some (m.run (assign (e.apply z) u))) : PathReplay i s := by
  have ready : Enabled (assign s u) :=
    ⟨d.hardware.machine.cr0,d.hardware.machine.cr4,d.hardware.flat,d.hardware.machine.lma⟩
  obtain ⟨r,t,post,go⟩ := body _ ready
  have prior : Preserves (withNextIP s u.Next_IP) (assign s u) := ⟨rfl,rfl,safe,mx⟩
  refine (post.before prior).afterRead op d e confined (fun _ => next) ?_
  intro z v
  rw [run z v]
  obtain ⟨st,b,es,_,rfl⟩ := v
  exact congrArg some (go (e.apply (perturb s st b es)))

theorem Sets.afterRead {target : Addr} (body : Sets target m)
    (op : Opcode i s esc c ip x n j keep) (d : DecoderState inst i s)
    (u : BusCpu) (e : MemEffect) (safe : SafeFlags s.RFLAGS u.RFLAGS) (mx : KeepsMX s u)
    (confined : UserAccess.Confined i e.stores) (next : Canonical target)
    (run : ∀ z, Prefix.Variant i s z → (decoder esc ip c).run (afterFetches z n) =
      some (m.run (assign (e.apply z) u))) : PathReplay i s := by
  have ready : Enabled (assign s u) :=
    ⟨d.hardware.machine.cr0,d.hardware.machine.cr4,d.hardware.flat,d.hardware.machine.lma⟩
  obtain ⟨a,r,t,post,pc,go⟩ := body _ ready
  have prior : Preserves (withNextIP s a) (withNextIP (assign s u) a) := ⟨rfl,rfl,safe,mx⟩
  refine (post.before prior).afterRead op d e confined (fun ok => (pc () ok).symm ▸ next) ?_
  intro z v
  rw [run z v]
  obtain ⟨st,b,es,_,rfl⟩ := v
  exact congrArg some (go (e.apply (perturb s st b es)))

end Kernel.Proofs.Direct.UserInstr.Fx
