from core17 import *
def run():
    import tower17, compact17, theta17
    tower=tower17.run()
    theta=theta17.run(tower)
    return dict(tower=tower,theta=theta,weil=compact17.run(tower))
