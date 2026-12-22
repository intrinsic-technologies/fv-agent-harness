import Kernel.Proofs.FlowCertJournal

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {x : View} {n : Nat} {Q : View → Prop} {pc : Addr} {op : Form}

theorem GuardPath.noStore (site : Site pc op) (ip : x.pc = pc)
    (g : op.guard x) (clean : ∀ s, (op.eval x s).write = .none)
    (cont : ∀ s, GuardPath n ((op.eval x s).apply x) Q) : GuardPath (n+1) x Q := by
  refine .issue (.inl ⟨site,?_⟩) ip g cont
  intro s
  rw [clean]
  intro _ _ hit
  cases hit

theorem GuardPath.branch {cc : BitVec 4} {d : BitVec 8}
    (site : Site pc (Form.jcc cc d)) (dst fall : Addr)
    (hd : pc+2+d.signExtend 64 = dst) (hf : pc+2 = fall) (low : dst.toNat < 2^30)
    (ip : x.pc = pc)
    (cont : GuardPath n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags)
      then dst else fall} Q) : GuardPath (n+1) x Q := by
  refine .noStore site ip ?_ (fun _ => rfl) fun _ => ?_
  · change _ → (x.pc + 2 + d.signExtend 64).toNat < 2^30
    rw [ip,hd]; exact fun _ => low
  · change GuardPath n {x with pc := if condHolds cc (StatusFlags.ofRFLAGS x.flags) then
        x.pc + 2 + d.signExtend 64 else x.pc+2} Q
    rw [ip,hd,hf]; exact cont

macro "path_reg " site:term:max " with " "[" facts:term,* "]" : tactic => `(tactic|
  (refine GuardPath.noStore $site rfl ?_ (fun _ => rfl) (fun _ => ?_)
   all_goals try direct_regs [$facts,*]))

macro "path_direct " site:term : tactic => `(tactic|
  (refine GuardPath.noStore $site rfl ?_ (fun _ => rfl) (fun _ => ?_)
   all_goals try direct_normalize))

macro "path_branch " site:term:max " to " target:term:max " else " fall:term:max : tactic =>
  `(tactic| (refine GuardPath.branch $site $target $fall (by decide +kernel) (by decide) (by decide) rfl ?_
             all_goals try direct_normalize))

end Kernel.Proofs.Direct.FlowCert
