import Kernel.Proofs.ServiceReplayAdmin

namespace Kernel.Proofs.Direct.Service.Replay
open X86.Machine Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open NicBar (readPhase adminPhase offerEvent sendEvent eventSuffix)
openEnaInternals
openEnaReplay
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {cfg : Config} {m : Ram}

private theorem response (s : Step cfg m) (req : Nat) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (addr : regWord cfg s.ram Reg.mmioResp 8 = 0x1600000) :
    Physical.readless (erase s) req = erase (readless s req) := by
  have ok : cfg.inDma 0x1600000 8 = true := insideDma dma (by decide) (by decide)
  simp only [Physical.readless,readless,ram,addr,ok,Bool.true_and]
  split
  · rw [scalar,scalar,scalar]
    · rfl
    all_goals intro j hj; exact aperture dma (by omega) (by omega)
  · rfl

private theorem choice {α β : Type} (f : α → β) {p : Prop} [Decidable p]
    {u v : β} {x y : α} (a : u = f x) (b : v = f y) :
    (if p then u else v) = f (if p then x else y) := by
  split <;> assumption

theorem control (s : Step cfg m) (i : Input) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (targets : DmaRun.ControlTargets s i)
    (aq : s.nic.ctrl.adminTail.isSome → i.adminReady → RunIngress.AqLayout cfg s.ram)
    (safe : i.adminReady → DmaRun.SafeAdmin s.nic s.ram) :
    Physical.serviceControl (erase s) i = erase (serviceControl s i) := by
  rw [NicBar.control_split]
  unfold Physical.serviceControl
  dsimp -zeta only [Id.run]
  extract_lets
  rename_i initial done send offer run old
  have last (a : Step cfg m)
      (target : NicBar.AenqRegs cfg a.ram ∨ a.nic.ctrl.pendingEvents = []) :
      send () (erase a) = erase (sendEvent a i) := by
    simp only [send,done,pure,sendEvent,nic,ram,NicBar.eventLink]
    rcases target with regs | empty
    · have base : regWord cfg a.ram Reg.aenqBase 8 = 0x1607000 := by
        rw [regs.base,Config.dmaBase,dma]
        rfl
      have ok : cfg.inDma 0x1607000 (16 * 64) = true :=
        insideDma dma (by decide) (by decide)
      have depth : regWord cfg a.ram Reg.aenqCaps 4 % 65536 = 16 := by rw [regs.caps]
      simp only [base,depth,ring (depth := 16) (stride := 64) ok]
      cases a.nic.ctrl.pendingEvents with
      | nil => rfl
      | cons data rest =>
        dsimp only
        apply choice erase
        · rw [bytes,bytes,scalar,ctrl]
          all_goals
            intro j hj
            try simp only [ByteArray.size_extract] at hj
            unfold ringEntry
            exact aperture dma (by omega) (by omega)
        · rfl
    · rw [empty]
  have accept (a : Step cfg m) (target : DmaRun.AenqTarget a) :
      offer () (erase a) = erase (eventSuffix a i) := by
    have offered : offer () (erase a) = send () (erase (offerEvent a i)) := by
      simp only [offer,offerEvent,nic,ctrl]
      cases i.event with
      | none => rfl
      | some ev =>
        dsimp only
        apply choice (fun x => send () (erase x))
        · apply choice (fun x => send () (erase x)) <;> rfl
        · rfl
    rw [offered]
    apply last
    rcases target with regs | ⟨empty,disabled⟩
    · left
      rw [NicBar.offerEvent_ram]
      exact regs
    · right
      rw [NicBar.offerEvent_disabled _ _ disabled]
      exact empty
  let t := readPhase s i
  have dispatch : run () (erase t) = offer () (erase (adminPhase t i)) := by
    simp only [run,adminPhase,nic,ctrl]
    cases posted : t.nic.ctrl.adminTail with
    | none => rfl
    | some tail =>
      dsimp only
      split
      · rename_i ready
        obtain ⟨layout,count,wire⟩ := afterRead i targets.read aq safe tail posted ready
        obtain ⟨base,depth⟩ := targets.admin.resolve_left (by change t.nic.ctrl.adminTail ≠ none; simp [posted])
        rw [admin (s := withCtrl t {t.nic.ctrl with adminTail := none}) i tail dma layout base
          depth count wire]
      · rfl
  refine Eq.trans ?_ (dispatch.trans (accept _ targets.event))
  simp only [initial,old,t,readPhase,nic,ctrl]
  cases request : s.nic.ctrl.readRequest with
  | none => rfl
  | some req =>
    dsimp only
    split
    · rw [response (withCtrl s {s.nic.ctrl with readRequest := none}) req dma
        (targets.read.resolve_left (by simp [request]))]
    · rfl

end Kernel.Proofs.Direct.Service.Replay
