import Kernel.Proofs.IngressRunCold

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress.Cold
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}

open Clock in
theorem clock (hb : Booted pin w e b) (sig : SignalSchedule) :
    Plan w e sig b 72 0 b (Clock.Done e sig b) := by
  have init := start (sig := sig) hb
  apply (init.follow hb (.refl _) (Rng.boot_certificate hb)).bind (m := 18)
  rintro i a ⟨seed,lo,x,rx,mx⟩
  have done : Rng.Returned e b (traceWith e sig b i) := by
    rw [seed.reached.actual]
    exact Rng.returned rx mx
  apply (seed.follow hb mx (entry_cert hb rx)).bind (m := 10)
  rintro j d ⟨entry,le,y,atRead,my⟩
  apply (entry.measure hb my ip2074f0 atRead.pc trivial).bind (m := 9)
  rintro l t ⟨sample,k,delay,rfl,pc,clear,edge,oracle,mt⟩
  let tick := e.clock.sample k
  have regs : t.cpu.GPR = ClockRead.stamp y.regs tick := mt.regs
  have ts : Timestamp e sig b k := by
    refine ⟨pc,clear,?_,?_,?_⟩ <;> unfold trace <;> rw [sample.reached.actual]
    · exact edge
    · rw [regs]; simp [ClockRead.stamp,tick]
    · rw [regs]; simp [ClockRead.stamp,tick]
  have stamped : Matches ⟨0x2074f2,ClockRead.stamp y.regs tick,y.flags,y.ram⟩ (view t) := by
    have next : (view t).pc = y.pc+2 := mt.pc
    rw [atRead.pc] at next
    exact ⟨next,regs,mt.flags,mt.mem⟩
  apply (sample.follow hb stamped (suffix atRead tick)).weaken
  rintro n c ⟨fin,last,z,rz,mz⟩
  exact ⟨fin,i,k,by omega,by omega,by omega,done,ts,x,z,rx,rz,mz⟩

theorem paging (hb : Booted pin w e b) (sig : SignalSchedule) :
    Plan w e sig b (72 + Paging.cost) 0 b (Paging.Done e sig b) := by
  apply (clock hb sig).bind (m := Paging.cost)
  rintro i c ⟨a,finish⟩
  have q := finish.returned
  have pc := a.reached.actual
  subst c
  apply (a.follow hb (.refl _) (Paging.run (Paging.caller hb q))).weaken
  rintro j d ⟨post,lo,y,r,matchView⟩
  obtain ⟨k,t,lower,mid,last,_⟩ := finish
  exact ⟨post,i,by omega,lo,q,r.actual matchView⟩

end Kernel.Proofs.Direct.RunIngress.Cold
