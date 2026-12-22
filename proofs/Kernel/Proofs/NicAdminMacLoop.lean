import Kernel.Proofs.NicAdminMacPartial
import Kernel.Proofs.NicAdminReady
import Kernel.Proofs.EntryRestoreStringFlow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac.Copy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Registry NicExec EgressRun EntryRestore.Handoff

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j n : Nat}
  {a b c b₀ : PlatformState} {u : Fin 6} {m r : Ram} {p : Addr}

def Kept (w : InitialWorld) (p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window 0x62a9c6 6 p

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.table (hw : valid w) (hp : BootPT.area p) : Kept w p := by
  refine ⟨Inputs.stable hw (Inputs.tables hp),?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Kept.reply (hw : valid w) (i : Fin 6) : Kept w (0x123feb8 + bump i.val) := by
  have ok : Inside Inputs 0x123feb8 6 := by direct_bounds
  refine ⟨Inputs.stable hw (ok.byte i.val i.isLt),?_⟩
  change ¬ Window _ _ (BitVec.ofNat 64 0x123feb8 + BitVec.ofNat 64 i.val)
  unfold Window
  rw [← BitVec.ofNat_add,addr_nat (by omega)]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Source.move (h : Source w m) (hw : valid w) (fr : Frame (Kept w) m r) : Source w r :=
  fun t => (fr _ (Kept.reply hw t)).trans (h t)

theorem Written.kept (out : Written w e sig u i b j c) :
    Frame (Kept w) b.cpu.external c.cpu.external := by
  have slot : Window 0x62a9c6 6 (MacLog.addr u) := by
    change Window _ _ (BitVec.ofNat 64 0x62a9c6 + BitVec.ofNat 64 u.val)
    unfold Window
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega
  unfold Window at slot
  refine Frame.trans ?_ (out.frame.mono fun _ h => h.1)
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  apply hp.2
  unfold Window
  omega

structure Position (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ a : PlatformState) (n i : Nat) (b : PlatformState) : Prop where
  ready : Live.Ready w e b
  state : traceWith e sig b₀ i = b
  phase : CopyPhase w e sig b₀ i n
  checks : ∀ l < i, MacLog.Checks w e sig b₀ l
  idle : FlowCert.AdminIdle b.nic.dev
  dev : b.nic.dev = a.nic.dev
  src : Source w b.cpu.external
  keep : KeepsRegs [0,1] a.cpu.GPR b.cpu.GPR
  frame : Frame (Kept w) a.cpu.external b.cpu.external
  strings : StringStep a b

theorem Position.readOnly (pre : Position w e sig b₀ a n i b)
    (path : Span e sig (PC.protect (Guarded w e sig)) i b j c)
    (strings : StringStep b c) (ready : Live.Ready w e c)
    (keep : KeepsRegs [0,1] b.cpu.GPR c.cpu.GPR)
    (fr : Frame (Resume.StableByte w) b.cpu.external c.cpu.external) :
    Position w e sig b₀ a n j c := by
  have hw := pre.ready.cpu.world
  obtain ⟨eq,dev,phase,checks⟩ := guardedPhase pre.phase hw pre.state pre.idle path
  have stable : Frame (Kept w) b.cpu.external c.cpu.external := fr.mono fun _ h => h.1
  refine ⟨ready,eq,phase,?_,dev.symm ▸ pre.idle,dev.trans pre.dev,pre.src.move hw stable,
    pre.keep.trans keep,pre.frame.trans stable,pre.strings.trans strings⟩
  exact fun l lt => (Nat.lt_or_ge l i).elim (pre.checks l) fun lo => checks l lo lt

theorem Position.put (pre : Position w e sig b₀ a u.val i b)
    (path : Span e sig (PC.protect (Quiet w e sig)) i b j c)
    (out : Written w e sig u i b j c) : Position w e sig b₀ a (u.val+1) j c := by
  have hw := pre.ready.cpu.world
  obtain ⟨eq,dev,phase,checks⟩ := out.advance pre.phase hw pre.state pre.idle
  have strings : StringStep b c :=
    ⟨path.fold (fun _ z => z.cpu.ES = b.cpu.ES) rfl (fun _ _ _ _ old _ q =>
      (quietES q.1).trans old),congrArg dfBit out.flags⟩
  refine ⟨out.ready,eq,phase,?_,dev.symm ▸ pre.idle,dev.trans pre.dev,
    pre.src.move hw out.kept,?_,pre.frame.trans out.kept,pre.strings.trans strings⟩
  · exact fun l lt => (Nat.lt_or_ge l i).elim (pre.checks l) fun lo => checks l lo lt
  · rw [out.regs]; exact pre.keep

def Loop (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ a : PlatformState) (n i : Nat) (b : PlatformState) :=
  Position w e sig b₀ a n i b ∧ b.cpu.RIP = next n ∧ b.cpu.GPR[0] = index n

def Loaded (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ a : PlatformState) (u : Fin 6) (i : Nat) (b : PlatformState) :=
  Position w e sig b₀ a u.val i b ∧ b.cpu.RIP = 0x209a79 ∧
    b.cpu.GPR[0] = index u.val ∧ b.cpu.GPR[1].setWidth 8 = (MacLog.byte w u).toBitVec

theorem Loop.loadLogged (pre : Loop w e sig b₀ a u.val i b)
    (he : EnvValid c6iMetalLayout e) (bx : a.cpu.GPR[3] = 0x123fe98) :
    Resume.PlanCost e sig (Logged w e sig b₀) 1 i b (Loaded w e sig b₀ a u) := by
  have pc : (view b).pc = 0x209a74 := pre.2.1.trans (ite_eq_right (Nat.ne_of_lt u.isLt))
  have base : (view b).regs[3] = 0x123fe98 := (pre.1.keep 3 (by decide) (by decide)).trans bx
  have cert := get (i := u) pc base pre.2.2 pre.1.src
  have path := StringStep.guarded (i := i) (sig := sig) he pre.1.ready cert.direction
  apply (path.history.map (Q := Logged w e sig b₀) fun _ _ _ _ _ q =>
    .guarded q).weaken
  rintro j c ⟨span,_,dir,live,y,⟨ip,regs,ram⟩,mt,fr⟩
  have rc : c.cpu.GPR = (view b).put 1 ((MacLog.byte w u).toBitVec.setWidth 64) :=
    mt.regs.trans regs
  rw [ram] at fr
  refine ⟨pre.1.readOnly span dir live ?_ fr,mt.pc.trans ip,?_,?_⟩
  · intro l bound off
    have ne : 1 ≠ l := fun eq => off (by simp [eq])
    simp [rc,View.put,view,ne]
  · simp [rc,View.put,view,pre.2.2]
  · simp [rc,View.put]

theorem Loaded.cycleLogged (pre : Loaded w e sig b₀ a u i b) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Logged w e sig b₀) 3 i b (Loop w e sig b₀ a (u.val+1)) := by
  have full := storing (i := i) (sig := sig) (u := u) he pre.1.ready pre.2.1 pre.2.2.1
    pre.2.2.2
  refine (full.history.map (Q := Logged w e sig b₀) fun _ _ _ _ _ q =>
    q.logged pre.1.phase pre.1.ready.cpu.world pre.1.state pre.1.idle).bind (m := 2) ?_
  rintro k d ⟨span,_,out⟩
  have saved := pre.1.put (span.map fun _ _ _ _ _ q => q.1) out
  have ax : (view d).regs[0] = index u.val := by
    change d.cpu.GPR[0] = _
    rw [out.regs,pre.2.2.1]
  have cert := advance (x := view d) (i := u) out.pc ax
  have path := StringStep.guarded (i := k) (sig := sig) he saved.ready cert.direction
  apply (path.history.map (Q := Logged w e sig b₀) fun _ _ _ _ _ q =>
    .guarded q).weaken
  rintro j c ⟨tail,_,dir,live,y,⟨ip,regs,ram⟩,mt,fr⟩
  have rc : c.cpu.GPR = (view d).put 0 (index (u.val+1)) := mt.regs.trans regs
  rw [ram] at fr
  refine ⟨saved.readOnly tail dir live ?_ fr,mt.pc.trans ip,?_⟩
  · intro l bound off
    have ne : 0 ≠ l := fun eq => off (by simp [eq])
    simp [rc,View.put,view,ne]
  · simp [rc,View.put]

theorem Loop.runLogged (pre : Loop w e sig b₀ a n i b) (he : EnvValid c6iMetalLayout e)
    (bx : a.cpu.GPR[3] = 0x123fe98) (remaining : Nat) (total : n + remaining = 6) :
    Resume.PlanCost e sig (Logged w e sig b₀) (4 * remaining) i b
      (Loop w e sig b₀ a 6) := by
  induction remaining generalizing n i b with
  | zero =>
    have h : n = 6 := by omega
    subst n
    exact .here pre
  | succ r ih =>
    let u : Fin 6 := ⟨n,by omega⟩
    rw [show 4*(r+1) = 1 + (3 + 4*r) by omega]
    refine (Loop.loadLogged (u := u) pre he bx).bind (m := 3 + 4*r) ?_
    intro j c loaded
    refine (loaded.cycleLogged he).bind (m := 4*r) ?_
    intro k d back
    exact ih back (by change n+1+r = 6; omega)

theorem Loop.load (pre : Loop w e sig b₀ a u.val i b)
    (he : EnvValid c6iMetalLayout e) (bx : a.cpu.GPR[3] = 0x123fe98) :
    Resume.PlanCost e sig (PC.protect (Quiet w e sig)) 1 i b (Loaded w e sig b₀ a u) :=
  (Loop.loadLogged (u := u) pre he bx).map (fun _ _ _ _ _ q => q.1)

end Kernel.Proofs.Direct.NicAdmin.Mac.Copy
