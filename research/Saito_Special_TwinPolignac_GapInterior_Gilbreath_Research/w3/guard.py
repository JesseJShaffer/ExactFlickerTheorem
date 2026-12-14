class Guard:
    def __init__(self):self.queries=0
    def prime_label(self,address):
        self.queries+=1
        raise PermissionError('physical labels are sealed')
